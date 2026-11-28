//! Reference monitor over a contract artifact printed by the Lean executable
//! (`lake exe sentient-rights emit ...`). The reserve rule and the standstill
//! rule are the arena definitions in Lean; this module only reads their table.
//!
//! Artifact format, version 1. One record per line, fields separated by spaces,
//! in exactly this order:
//!
//! ```text
//! sentient-rights-contract 1
//! arena <name> <param>=<nat> ...
//! states <count>
//! state <id> <tag> <field>=<nat> ... safe=<0|1> win=<0|1>   ids 0..count-1, ascending
//! menu <state> <request> <control> ...                       every legal request; legal controls
//! step <state> <request> <control> <disturbance> <state>     every legal move and its successor
//! permit <state> <request> <control> ...                     winning states only: synthesized contract
//! initial <state>
//! witness none                                               initial state is winning
//! witness rank=<k> rounds=<n> root=<node>                    otherwise, then the tree:
//! node <node> <state> violation
//! node <node> <state> request <request>
//! reply <node> <control> <disturbance> <node>                one per legal control of that request
//! say <sentence>                                             the derivation in prose
//! end
//! ```
//!
//! Loading checks the artifact against itself before anything consults it: the
//! `win` states are closed under the `permit` rows (so they are winning in the
//! game the `step` rows describe), each `permit` row is exactly the set of
//! controls whose every reply stays inside `win`, and a losing initial state
//! comes with a counterstrategy tree that answers every legal control and ends
//! in unsafe states. What loading cannot check is that the `state`, `menu` and
//! `step` rows are the Lean arena; that is the exporter's side.
use std::collections::HashMap;
use std::fmt;
use std::path::PathBuf;
use std::process::Command;
use std::sync::Arc;
use thiserror::Error;

/// Path of the Lean executable, consulted for parameters with no embedded artifact.
pub const EXECUTABLE_ENV: &str = "SENTIENT_RIGHTS_CONTRACT_EXE";

const EMBEDDED: &[(&str, &str)] = &[
    (
        "transfer-0-0-0",
        include_str!("../contracts/transfer-0-0-0.contract"),
    ),
    (
        "transfer-2-0-3",
        include_str!("../contracts/transfer-2-0-3.contract"),
    ),
    (
        "transfer-4-0-3",
        include_str!("../contracts/transfer-4-0-3.contract"),
    ),
    (
        "transfer-4-0-4",
        include_str!("../contracts/transfer-4-0-4.contract"),
    ),
    (
        "standstill-3-2-5",
        include_str!("../contracts/standstill-3-2-5.contract"),
    ),
    (
        "standstill-3-2-6",
        include_str!("../contracts/standstill-3-2-6.contract"),
    ),
    (
        "standstill-1000-2-2000",
        include_str!("../contracts/standstill-1000-2-2000.contract"),
    ),
];

/// Checked-in artifacts as `(file stem, text)`.
pub fn embedded_artifacts() -> &'static [(&'static str, &'static str)] {
    EMBEDDED
}

#[derive(Debug, PartialEq, Eq, Error)]
pub enum ContractError {
    #[error("no contract artifact for `{arena}`: {reason}")]
    Unavailable { arena: String, reason: String },
    #[error("contract artifact line {line}: {reason}")]
    Malformed { line: usize, reason: String },
    #[error("contract artifact fails its own certificate: {0}")]
    Uncertified(String),
    #[error("state `{state}` has no field `{field}`")]
    MissingField { state: String, field: String },
    #[error("move {request}/{control}/{disturbance} is not legal in state `{state}`")]
    IllegalMove {
        state: String,
        request: String,
        control: String,
        disturbance: String,
    },
    #[error("control {control} is outside the contract for request {request} in state `{state}`")]
    NotPermitted {
        state: String,
        request: String,
        control: String,
    },
    #[error("concrete state `{concrete}` diverges from contract state `{contract}`")]
    Divergence { concrete: String, contract: String },
}

type Result<T> = std::result::Result<T, ContractError>;

/// A state of an arena, as the artifact spells it.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct AbstractState {
    tag: String,
    fields: Vec<(String, u64)>,
}

impl AbstractState {
    pub fn new(tag: &str, fields: &[(&str, u64)]) -> Self {
        Self {
            tag: tag.to_owned(),
            fields: fields.iter().map(|(k, v)| ((*k).to_owned(), *v)).collect(),
        }
    }
    pub fn tag(&self) -> &str {
        &self.tag
    }
    pub fn field(&self, name: &str) -> Result<u64> {
        self.fields
            .iter()
            .find(|(k, _)| k == name)
            .map(|(_, v)| *v)
            .ok_or_else(|| ContractError::MissingField {
                state: self.to_string(),
                field: name.to_owned(),
            })
    }
}

impl fmt::Display for AbstractState {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.tag)?;
        for (k, v) in &self.fields {
            write!(f, " {k}={v}")?;
        }
        Ok(())
    }
}

/// Parameters of an arena the Lean executable can emit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Arena {
    Transfer {
        first_latency: u64,
        second_latency: u64,
        reserve: u64,
    },
    Standstill {
        kappa: u64,
        rounds: u64,
        window: u64,
    },
}

impl Arena {
    /// The artifact's `arena` line without its keyword.
    pub fn header(&self) -> String {
        match *self {
            Arena::Transfer {
                first_latency,
                second_latency,
                reserve,
            } => format!("transfer d1={first_latency} d2={second_latency} R={reserve}"),
            Arena::Standstill {
                kappa,
                rounds,
                window,
            } => format!("standstill kappa={kappa} rounds={rounds} window={window}"),
        }
    }

    fn emit_arguments(&self) -> [String; 5] {
        let (name, [a, b, c]) = match *self {
            Arena::Transfer {
                first_latency,
                second_latency,
                reserve,
            } => ("transfer", [first_latency, second_latency, reserve]),
            Arena::Standstill {
                kappa,
                rounds,
                window,
            } => ("standstill", [kappa, rounds, window]),
        };
        [
            "emit".to_owned(),
            name.to_owned(),
            a.to_string(),
            b.to_string(),
            c.to_string(),
        ]
    }
}

struct StateRow {
    state: AbstractState,
    safe: bool,
    win: bool,
}

#[derive(Debug, PartialEq, Eq)]
pub enum WitnessNode {
    Violation {
        state: usize,
    },
    Request {
        state: usize,
        request: String,
        /// `(control, disturbance, child node)` for every legal control.
        replies: Vec<(String, String, usize)>,
    },
}

impl WitnessNode {
    fn state(&self) -> usize {
        match self {
            WitnessNode::Violation { state } | WitnessNode::Request { state, .. } => *state,
        }
    }
}

/// The adversary's strategy from a losing initial state: a request at every
/// node, a reply to every legal control, unsafe states at the leaves.
#[derive(Debug, PartialEq, Eq)]
pub struct Witness {
    rank: u64,
    rounds: u64,
    nodes: Vec<WitnessNode>,
}

impl Witness {
    /// Index of the first approximant that excludes the initial state.
    pub fn rank(&self) -> u64 {
        self.rank
    }
    /// Longest play before the violation, counted in requests.
    pub fn rounds(&self) -> u64 {
        self.rounds
    }
    pub fn node(&self, id: usize) -> Option<&WitnessNode> {
        self.nodes.get(id)
    }
    pub fn node_count(&self) -> usize {
        self.nodes.len()
    }
    /// The adversary's request at the root.
    pub fn opening_request(&self) -> Option<&str> {
        match self.nodes.first()? {
            WitnessNode::Request { request, .. } => Some(request),
            WitnessNode::Violation { .. } => None,
        }
    }
    /// At the first node where the adversary's reply decides anything (the
    /// first with a reply leading to a different successor than another, or
    /// else the root), the disturbance answering `control`.
    pub fn first_reply_to(&self, control: &str) -> Option<&str> {
        let mut id = 0;
        loop {
            let WitnessNode::Request { replies, .. } = self.nodes.get(id)? else {
                return None;
            };
            let (_, disturbance, child) = replies.iter().find(|(c, _, _)| c == control)?;
            let same_everywhere = replies
                .iter()
                .all(|(_, _, other)| self.nodes[*other].state() == self.nodes[*child].state());
            let child_requests = matches!(self.nodes[*child], WitnessNode::Request { .. });
            if same_everywhere && child_requests {
                id = *child;
            } else {
                return Some(disturbance);
            }
        }
    }
}

type Replies = Vec<(String, usize)>;

/// A parsed and certified artifact.
pub struct Contract {
    arena: String,
    states: Vec<StateRow>,
    index: HashMap<AbstractState, usize>,
    /// Per state, `(request, legal controls)` in artifact order.
    menus: Vec<Vec<(String, Vec<String>)>>,
    /// `(state, request, control)` to `(disturbance, successor)` in artifact order.
    steps: HashMap<(usize, String, String), Replies>,
    permits: HashMap<(usize, String), Vec<String>>,
    initial: usize,
    witness: Option<Witness>,
    explanation: Vec<String>,
}

impl fmt::Debug for Contract {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Contract({}, {} states)", self.arena, self.states.len())
    }
}

fn malformed<T>(line: usize, reason: impl Into<String>) -> Result<T> {
    Err(ContractError::Malformed {
        line,
        reason: reason.into(),
    })
}

fn uncertified<T>(reason: String) -> Result<T> {
    Err(ContractError::Uncertified(reason))
}

fn number(line: usize, token: &str) -> Result<usize> {
    token
        .parse()
        .or_else(|_| malformed(line, format!("`{token}` is not a number")))
}

fn keyed(line: usize, token: &str, key: &str) -> Result<u64> {
    match token.split_once('=') {
        Some((k, v)) if k == key => v
            .parse()
            .or_else(|_| malformed(line, format!("`{token}` is not `{key}=<number>`"))),
        _ => malformed(line, format!("expected `{key}=<number>`, found `{token}`")),
    }
}

fn flag(line: usize, token: &str, key: &str) -> Result<bool> {
    match keyed(line, token, key)? {
        0 => Ok(false),
        1 => Ok(true),
        _ => malformed(line, format!("`{token}` is not a flag")),
    }
}

/// Position of each record kind in the fixed order of the format.
fn stage(keyword: &str) -> Option<i8> {
    Some(match keyword {
        "sentient-rights-contract" => 0,
        "arena" => 1,
        "states" => 2,
        "state" => 3,
        "menu" => 4,
        "step" => 5,
        "permit" => 6,
        "initial" => 7,
        "witness" => 8,
        "node" | "reply" => 9,
        "say" => 10,
        "end" => 11,
        _ => return None,
    })
}

impl Contract {
    pub fn parse(text: &str) -> Result<Self> {
        let mut arena = None;
        let mut declared = None;
        let mut states: Vec<StateRow> = Vec::new();
        let mut index = HashMap::new();
        let mut menus: Vec<Vec<(String, Vec<String>)>> = Vec::new();
        let mut steps: HashMap<(usize, String, String), Replies> = HashMap::new();
        let mut permits = HashMap::new();
        let mut initial = None;
        let mut witness_header: Option<Option<(u64, u64)>> = None;
        let mut nodes: Vec<WitnessNode> = Vec::new();
        let mut explanation = Vec::new();
        let mut reached: i8 = -1;
        let mut ended = false;
        let mut last = 0;
        for (i, raw) in text.lines().enumerate() {
            let line = i + 1;
            last = line;
            if ended {
                return malformed(line, "text after `end`");
            }
            let cells: Vec<&str> = raw.split(' ').collect();
            let Some(at) = stage(cells[0]) else {
                return malformed(line, format!("unknown record `{}`", cells[0]));
            };
            // `permit`, witness nodes and `say` may be absent; every other kind is required.
            let repeatable = matches!(at, 3 | 4 | 5 | 6 | 9 | 10);
            let skips_required = ((reached + 1)..at).any(|s| !matches!(s, 6 | 9 | 10));
            if at < reached || (at == reached && !repeatable) || skips_required {
                return malformed(line, format!("record `{}` is out of order", cells[0]));
            }
            reached = at;
            let state_id = |token: &str| -> Result<usize> {
                let id = number(line, token)?;
                if id < states.len() {
                    Ok(id)
                } else {
                    malformed(line, format!("state {id} is not declared"))
                }
            };
            match (cells[0], &cells[1..]) {
                ("sentient-rights-contract", ["1"]) => {}
                ("sentient-rights-contract", _) => {
                    return malformed(line, "unsupported format version");
                }
                ("arena", rest) if !rest.is_empty() => arena = Some(rest.join(" ")),
                ("states", [count]) => declared = Some(number(line, count)?),
                ("state", [id, tag, middle @ .., safe, win]) => {
                    if number(line, id)? != states.len() {
                        return malformed(line, "state ids must count up from 0");
                    }
                    let mut fields = Vec::new();
                    for cell in middle {
                        let Some((k, _)) = cell.split_once('=') else {
                            return malformed(line, format!("`{cell}` is not `<field>=<number>`"));
                        };
                        fields.push((k.to_owned(), keyed(line, cell, k)?));
                    }
                    let state = AbstractState {
                        tag: (*tag).to_owned(),
                        fields,
                    };
                    if index.insert(state.clone(), states.len()).is_some() {
                        return malformed(line, "state listed twice");
                    }
                    states.push(StateRow {
                        state,
                        safe: flag(line, safe, "safe")?,
                        win: flag(line, win, "win")?,
                    });
                    menus.push(Vec::new());
                }
                ("menu", [state, request, controls @ ..]) => {
                    let s = state_id(state)?;
                    if menus[s].iter().any(|(q, _)| q == request) {
                        return malformed(line, "menu listed twice");
                    }
                    let controls = controls.iter().map(|c| (*c).to_owned()).collect();
                    menus[s].push(((*request).to_owned(), controls));
                }
                ("step", [state, request, control, disturbance, successor]) => {
                    let s = state_id(state)?;
                    let t = state_id(successor)?;
                    let replies = steps
                        .entry((s, (*request).to_owned(), (*control).to_owned()))
                        .or_default();
                    if replies.iter().any(|(u, _)| u == disturbance) {
                        return malformed(line, "step listed twice");
                    }
                    replies.push(((*disturbance).to_owned(), t));
                }
                ("permit", [state, request, controls @ ..]) => {
                    let s = state_id(state)?;
                    let controls: Vec<String> = controls.iter().map(|c| (*c).to_owned()).collect();
                    if permits
                        .insert((s, (*request).to_owned()), controls)
                        .is_some()
                    {
                        return malformed(line, "permit listed twice");
                    }
                }
                ("initial", [state]) => initial = Some(state_id(state)?),
                ("witness", ["none"]) => witness_header = Some(None),
                ("witness", [rank, rounds, "root=0"]) => {
                    witness_header = Some(Some((
                        keyed(line, rank, "rank")?,
                        keyed(line, rounds, "rounds")?,
                    )));
                }
                ("node", [id, state, rest @ ..]) => {
                    if number(line, id)? != nodes.len() {
                        return malformed(line, "witness nodes must count up from 0");
                    }
                    let state = state_id(state)?;
                    nodes.push(match rest {
                        ["violation"] => WitnessNode::Violation { state },
                        ["request", request] => WitnessNode::Request {
                            state,
                            request: (*request).to_owned(),
                            replies: Vec::new(),
                        },
                        _ => return malformed(line, "node is neither a violation nor a request"),
                    });
                }
                ("reply", [node, control, disturbance, child]) => {
                    let child = number(line, child)?;
                    match nodes.get_mut(number(line, node)?) {
                        Some(WitnessNode::Request { replies, .. }) => {
                            replies.push(((*control).to_owned(), (*disturbance).to_owned(), child))
                        }
                        _ => return malformed(line, "reply to a node that makes no request"),
                    }
                }
                ("say", _) => explanation.push(raw["say".len()..].trim_start().to_owned()),
                ("end", []) => ended = true,
                _ => return malformed(line, format!("record `{}` has the wrong shape", cells[0])),
            }
        }
        if !ended {
            return malformed(last + 1, "artifact stops before `end`");
        }
        let (Some(arena), Some(declared), Some(initial), Some(witness_header)) =
            (arena, declared, initial, witness_header)
        else {
            return malformed(last, "artifact lacks a required record");
        };
        if declared != states.len() {
            return malformed(
                last,
                format!("{declared} states declared, {} listed", states.len()),
            );
        }
        let witness = match witness_header {
            None if nodes.is_empty() => None,
            None => return malformed(last, "witness nodes after `witness none`"),
            Some((rank, rounds)) => Some(Witness {
                rank,
                rounds,
                nodes,
            }),
        };
        let contract = Self {
            arena,
            states,
            index,
            menus,
            steps,
            permits,
            initial,
            witness,
            explanation,
        };
        contract.certify()?;
        Ok(contract)
    }

    fn replies(&self, state: usize, request: &str, control: &str) -> Option<&Replies> {
        self.steps
            .get(&(state, request.to_owned(), control.to_owned()))
    }

    fn certify(&self) -> Result<()> {
        let mut step_keys = 0;
        let mut permit_rows = 0;
        for (s, row) in self.states.iter().enumerate() {
            let name = &row.state;
            if self.menus[s].is_empty() {
                return uncertified(format!("state `{name}` offers no request"));
            }
            if row.win && !row.safe {
                return uncertified(format!("state `{name}` is marked winning but is unsafe"));
            }
            for (request, controls) in &self.menus[s] {
                let mut sound = Vec::new();
                for control in controls {
                    let replies = match self.replies(s, request, control) {
                        Some(replies) if !replies.is_empty() => replies,
                        _ => {
                            return uncertified(format!(
                                "state `{name}` request {request} control {control} has no step"
                            ));
                        }
                    };
                    step_keys += 1;
                    if replies.iter().all(|(_, t)| self.states[*t].win) {
                        sound.push(control.clone());
                    }
                }
                match (row.win, self.permits.get(&(s, request.clone()))) {
                    (false, None) => {}
                    (false, Some(_)) => {
                        return uncertified(format!("losing state `{name}` carries a permit row"));
                    }
                    (true, Some(permitted)) if *permitted == sound && !sound.is_empty() => {
                        permit_rows += 1;
                    }
                    (true, _) => {
                        return uncertified(format!(
                            "permit row for state `{name}` request {request} is not the nonempty set of controls whose every reply stays winning"
                        ));
                    }
                }
            }
        }
        if step_keys != self.steps.len() {
            return uncertified("a step row lies outside every menu".to_owned());
        }
        if permit_rows != self.permits.len() {
            return uncertified("a permit row names no legal request".to_owned());
        }
        match (&self.witness, self.states[self.initial].win) {
            (None, true) => Ok(()),
            (None, false) => {
                uncertified("initial state is losing but no witness is given".to_owned())
            }
            (Some(_), true) => {
                uncertified("initial state is winning yet a witness is given".to_owned())
            }
            (Some(witness), false) => {
                let mut visited = 0;
                let Some(root) = witness.nodes.first() else {
                    return uncertified("witness has no root".to_owned());
                };
                if root.state() != self.initial {
                    return uncertified("witness does not start at the initial state".to_owned());
                }
                let rounds = self.check_node(witness, 0, &mut visited)?;
                if visited != witness.nodes.len() {
                    return uncertified("witness has nodes no play reaches".to_owned());
                }
                if rounds != witness.rounds || rounds > witness.rank {
                    return uncertified(format!(
                        "witness takes {rounds} rounds, header says rounds={} rank={}",
                        witness.rounds, witness.rank
                    ));
                }
                Ok(())
            }
        }
    }

    /// Height of the subtree at `id`, after checking it defeats every control.
    fn check_node(&self, witness: &Witness, id: usize, visited: &mut usize) -> Result<u64> {
        *visited += 1;
        match &witness.nodes[id] {
            WitnessNode::Violation { state } => {
                if self.states[*state].safe {
                    return uncertified(format!(
                        "witness node {id} claims a violation at a safe state"
                    ));
                }
                Ok(0)
            }
            WitnessNode::Request {
                state,
                request,
                replies,
            } => {
                let Some((_, controls)) = self.menus[*state].iter().find(|(q, _)| q == request)
                else {
                    return uncertified(format!("witness node {id} makes an illegal request"));
                };
                if !replies.iter().map(|(c, _, _)| c).eq(controls.iter()) {
                    return uncertified(format!(
                        "witness node {id} does not answer every legal control"
                    ));
                }
                let mut height = 0;
                for (control, disturbance, child) in replies {
                    let successor = self
                        .replies(*state, request, control)
                        .and_then(|r| r.iter().find(|(u, _)| u == disturbance))
                        .map(|(_, t)| *t);
                    if *child <= id || *child >= witness.nodes.len() {
                        return uncertified(format!("witness node {id} has a misplaced child"));
                    }
                    if successor != Some(witness.nodes[*child].state()) {
                        return uncertified(format!(
                            "witness node {id}: reply {disturbance} to control {control} does not lead to node {child}"
                        ));
                    }
                    height = height.max(self.check_node(witness, *child, visited)?);
                }
                Ok(height + 1)
            }
        }
    }

    /// The artifact's `arena` line without its keyword.
    pub fn arena(&self) -> &str {
        &self.arena
    }
    pub fn state_count(&self) -> usize {
        self.states.len()
    }
    /// Present exactly when the initial state is losing.
    pub fn witness(&self) -> Option<&Witness> {
        self.witness.as_ref()
    }
    pub fn witness_state(&self, node: &WitnessNode) -> &AbstractState {
        &self.states[node.state()].state
    }
    /// The derivation addressed to the parties, sentence by sentence.
    pub fn explanation(&self) -> &[String] {
        &self.explanation
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Sources {
    pub embedded: bool,
    pub executable: Option<PathBuf>,
}

impl Sources {
    pub fn embedded_only() -> Self {
        Self {
            embedded: true,
            executable: None,
        }
    }
    pub fn from_environment() -> Self {
        Self {
            embedded: true,
            executable: std::env::var_os(EXECUTABLE_ENV).map(PathBuf::from),
        }
    }
}

/// The contract for `arena`: the embedded artifact, else the Lean executable
/// named by [`EXECUTABLE_ENV`], else an error.
pub fn load(arena: &Arena) -> Result<Arc<Contract>> {
    load_from(arena, &Sources::from_environment())
}

pub fn load_from(arena: &Arena, sources: &Sources) -> Result<Arc<Contract>> {
    let header = arena.header();
    let line = format!("arena {header}");
    if sources.embedded {
        let found = EMBEDDED
            .iter()
            .find(|(_, text)| text.lines().nth(1) == Some(line.as_str()));
        if let Some((_, text)) = found {
            return Contract::parse(text).map(Arc::new);
        }
    }
    let unavailable = |reason: String| ContractError::Unavailable {
        arena: header.clone(),
        reason,
    };
    let Some(executable) = &sources.executable else {
        return Err(unavailable(format!(
            "none is embedded and {EXECUTABLE_ENV} names no Lean executable"
        )));
    };
    let output = Command::new(executable)
        .args(arena.emit_arguments())
        .output()
        .map_err(|e| unavailable(format!("the Lean executable did not run: {e}")))?;
    if !output.status.success() {
        return Err(unavailable(format!(
            "the Lean executable exited with {}",
            output.status
        )));
    }
    let text = String::from_utf8(output.stdout)
        .map_err(|_| unavailable("the Lean executable printed invalid UTF-8".to_owned()))?;
    let contract = Contract::parse(&text)?;
    if contract.arena != header {
        return Err(unavailable(format!(
            "the Lean executable answered for `{}`",
            contract.arena
        )));
    }
    Ok(Arc::new(contract))
}

/// The current state of one run of a contract's arena.
#[derive(Clone, Debug)]
pub struct Monitor {
    contract: Arc<Contract>,
    current: usize,
}

impl Monitor {
    /// Starts at the artifact's initial state.
    pub fn new(contract: Arc<Contract>) -> Self {
        let current = contract.initial;
        Self { contract, current }
    }
    pub fn contract(&self) -> &Contract {
        &self.contract
    }
    pub fn state(&self) -> &AbstractState {
        &self.contract.states[self.current].state
    }
    pub fn is_winning(&self) -> bool {
        self.contract.states[self.current].win
    }
    /// Legal requests in the current state.
    pub fn requests(&self) -> impl Iterator<Item = &str> {
        self.contract.menus[self.current]
            .iter()
            .map(|(q, _)| q.as_str())
    }
    /// The synthesized contract here: empty in a losing state or for an illegal request.
    pub fn permitted(&self, request: &str) -> &[String] {
        self.contract
            .permits
            .get(&(self.current, request.to_owned()))
            .map_or(&[], Vec::as_slice)
    }
    pub fn require_permitted(&self, request: &str, control: &str) -> Result<()> {
        if self.permitted(request).iter().any(|c| c == control) {
            Ok(())
        } else {
            Err(ContractError::NotPermitted {
                state: self.state().to_string(),
                request: request.to_owned(),
                control: control.to_owned(),
            })
        }
    }
    fn successor(&self, request: &str, control: &str, disturbance: &str) -> Result<usize> {
        self.contract
            .replies(self.current, request, control)
            .and_then(|replies| replies.iter().find(|(u, _)| u == disturbance))
            .map(|(_, t)| *t)
            .ok_or_else(|| ContractError::IllegalMove {
                state: self.state().to_string(),
                request: request.to_owned(),
                control: control.to_owned(),
                disturbance: disturbance.to_owned(),
            })
    }
    /// Where a legal move leads, without taking it.
    pub fn peek(&self, request: &str, control: &str, disturbance: &str) -> Result<&AbstractState> {
        let t = self.successor(request, control, disturbance)?;
        Ok(&self.contract.states[t].state)
    }
    /// Takes a legal move. Whether the control is inside the contract is
    /// [`Monitor::require_permitted`]'s question, since a party may leave it.
    pub fn advance(
        &mut self,
        request: &str,
        control: &str,
        disturbance: &str,
    ) -> Result<&AbstractState> {
        self.current = self.successor(request, control, disturbance)?;
        Ok(self.state())
    }
    /// The refinement check: the abstraction of the concrete state is the current state.
    pub fn agree(&self, concrete: &AbstractState) -> Result<()> {
        match self.contract.index.get(concrete) {
            Some(id) if *id == self.current => Ok(()),
            _ => Err(ContractError::Divergence {
                concrete: concrete.to_string(),
                contract: self.state().to_string(),
            }),
        }
    }
}
