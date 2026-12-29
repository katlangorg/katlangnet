//! Deciding [fixed verdicts][law] from the shared, written path facts.
//! A known provider in the provisional graph is not enough. Each
//! transparent edge used to reach it must itself be fixed.
//! conformance: closed-list-must-fallback-name-is-checked,
//! closed-list-may-fallback-name-is-runtime.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/evaluator-and-hosting.md#source-loading-and-deferred-modules

use super::{
    Chain, Declaration, Definition, Facts, Graph, Index, Instance, Link, Member, Miss, Namespace,
    Node, Resolution, Route, Scopes, Summary, Term, plain,
};
use crate::walk::{Pending, Position};

#[derive(Clone, Copy)]
enum Question {
    Receiver,
    /// Detection established a certain lexical error or a retaining miss.
    ClosedMiss,
    Declaration,
    Target,
    Missing,
    /// Whether a target opened by an enclosing level can be a module.
    Opened,
}

/// The tree that a question is asked about. Detection asks about the clause
/// as written. Resolution asks about what detection leaves, which has no
/// markers. Validation of the opens follows resolution, so every inferred
/// list and alias of the clause is known to it.
#[derive(Clone, Copy)]
enum View {
    Written,
    /// Written facts that settle the receiver of a certain miss.
    ClosedMiss,
    Detected,
    Completed,
}

/// How the text of a body gives its structure.
#[derive(Clone, Copy)]
enum Shape {
    Own,
    /// A module can still turn the body into a reference.
    Undecided,
    Reference,
}

/// Only a structural miss established by detection can use the receiver's
/// own inference. A later confirmation of a possible miss is insufficient.
fn receiver_question(route: Route, fallback: Resolution, directive: Member) -> Question {
    if !matches!(route, Route::Extension(Miss::Always)) {
        return Question::Receiver;
    }
    match fallback {
        Resolution::Missing | Resolution::Ambiguous(_) => Question::ClosedMiss,
        Resolution::Direct(m) if m.0 == directive.0 => Question::ClosedMiss,
        Resolution::Unused
        | Resolution::Pending
        | Resolution::Present
        | Resolution::Parameter(_)
        | Resolution::Direct(_)
        | Resolution::Opened(..) => Question::Receiver,
    }
}

/// A lone path rooted at the body's own inferred input makes a
/// calculation with its own members. An enclosing input would instead
/// give a runtime reference. The caller also checks the written chain
/// and the opens for possible module dependencies.
fn input_receiver(id: Instance, summary: &Summary, head: Resolution) -> Option<Shape> {
    if !matches!(head, Resolution::Parameter(owner) if owner.0 == id.0) {
        return None;
    }
    if own_calculation(id, summary) {
        Some(Shape::Own)
    } else {
        Some(Shape::Undecided)
    }
}

/// A member fallback can introduce the input even when the head
/// is an ordinary property. The row must have settled as a calculation
/// with its own namespace. A runtime reference does not qualify.
fn own_calculation(id: Instance, summary: &Summary) -> bool {
    summary.complete
        && summary.has_input
        && matches!(summary.link, Link::Calculation)
        && matches!(summary.surface, Namespace::Known(surface) if surface.0 == id.0)
}

fn calculation_receiver(id: Instance, summary: &Summary, head: Resolution) -> Option<Shape> {
    if let Some(shape) = input_receiver(id, summary, head) {
        return Some(shape);
    }
    // In A = D.bar the miss itself can infer bar. A possibly
    // transparent path with no settled input keeps its usual chase.
    if own_calculation(id, summary) {
        Some(Shape::Own)
    } else {
        None
    }
}

/// A declaration and the level that the path found it in. A function of
/// the prelude can have a second name in a nested namespace.
#[derive(Clone, Copy)]
struct Place {
    body: Instance,
    at: Instance,
}

impl Place {
    fn member(arena: &Graph, m: Member) -> Self {
        let p = arena.property(m);
        Self {
            body: p.body,
            at: p.owner,
        }
    }

    fn block(scopes: &Scopes, body: Instance) -> Self {
        let at = match scopes.level(body).parent {
            Some(parent) => parent,
            None => body,
        };
        Self { body, at }
    }
}

/// Whether a level counts as one of the clause that holds `site`. The
/// levels around the clause do not, and no module does. A namespace that
/// one of those levels holds counts, although the clause did not write it.
/// What it declares waits for the selection too.
fn held(arena: &Graph, scopes: &Scopes, site: Instance, level: Instance) -> bool {
    if scopes.level(level).region != 0 {
        return true;
    }
    let mut around = Index::new();
    let mut cursor = Some(site);
    while let Some(id) = cursor {
        if scopes.level(id).region == 0 {
            around.insert(id.0, 0, ());
        }
        cursor = scopes.level(id).parent;
    }
    let mut inside = false;
    let mut cursor = Some(level);
    while let Some(id) = cursor {
        if around.get(id.0, 0).is_some() {
            return inside;
        }
        if arena.body(id).module.is_some() {
            return false;
        }
        inside = true;
        cursor = scopes.level(id).parent;
    }
    false
}

/// Whether the parameters of a declaration are fixed. A written list and a
/// family are. An inferred list of the clause is if no module can reach it.
fn signature(arena: &Graph, scopes: &Scopes, site: Instance, found: Place) -> bool {
    if matches!(
        arena.body(found.body).kind,
        Definition::Written | Definition::Family
    ) {
        return true;
    }
    let level = scopes.level(found.body);
    if level.region == 0 {
        !held(arena, scopes, site, found.at)
    } else {
        !level.reaches && level.fixed_list
    }
}

/// A carrier that a waiting clause declares has a structure of its own.
/// Validation does not describe it before the clause is selected.
fn hidden(arena: &Graph, scopes: &Scopes, view: View, found: Place) -> bool {
    matches!(view, View::Completed)
        && scopes.level(found.body).region != 0
        && matches!(arena.body(found.body).kind, Definition::Alias { .. })
}

fn take_step(steps: &mut Pending<crate::graph::Name>) -> Option<crate::graph::Name> {
    if let Some(&member) = steps.pop() {
        Some(member)
    } else {
        None
    }
}

fn fixed_bindings(arena: &Graph, scopes: &Scopes, site: Instance) -> bool {
    let mut cursor = Some(site);
    let mut fixed = true;
    while let Some(id) = cursor {
        fixed = scopes.fixed_binding(arena, id);
        cursor = if fixed { scopes.level(id).parent } else { None };
    }
    fixed
}

impl Facts {
    fn algorithm(&self, arena: &Graph, row: Node) -> bool {
        matches!(arena.expr(row).term, Term::Dot { member, arguments: None, .. }
            if member.0 == self.prelude.algorithm.0)
    }

    /// Whether completion left a lone name or path in place. A module can
    /// still supply what it denotes.
    pub(crate) fn unresolved(&self, arena: &Graph, id: Instance) -> bool {
        let body = arena.body(id);
        if matches!(body.kind, Definition::Alias { .. })
            || self.lone(id).is_none()
            || !super::unbraced(arena, id)
            || !arena.items(body.parameters).is_empty()
        {
            return false;
        }
        let Some(n) = arena.only(body.output) else {
            return false;
        };
        super::referring(arena.expr(n).term)
            && (super::static_path(arena, n) || self.algorithm(arena, n))
    }

    #[expect(clippy::get_first, reason = "K2: pinned extraction models slice.get")]
    fn shape(
        &self,
        arena: &Graph,
        scopes: &Scopes,
        site: Instance,
        found: Place,
        view: View,
    ) -> Shape {
        let id = found.body;
        let body = arena.body(id);
        if matches!(view, View::Completed)
            && let Definition::Alias { reference, .. } = body.kind
        {
            return if reference {
                Shape::Reference
            } else {
                Shape::Own
            };
        }
        if self.lone(id).is_none() || !super::unbraced(arena, id) {
            return Shape::Own;
        }
        // Detection has given the completed body the inputs that keep it
        // from being a reference.
        let (row, open) = match view {
            View::Written | View::ClosedMiss | View::Detected => (self.lone(id), true),
            View::Completed => (
                arena.only(body.output),
                arena.items(body.parameters).is_empty(),
            ),
        };
        let Some(n) = row else {
            return Shape::Own;
        };
        // A = x and A = ~x both have their own structure when x is an
        // established input of A. A signature alone cannot settle a miss.
        if matches!(view, View::ClosedMiss)
            && let Some(shape) = calculation_receiver(
                id,
                self.summary(id),
                self.reference(super::queries::path_head(arena, n))
                    .resolution,
            )
        {
            return if signature(arena, scopes, site, found) && scopes.fixed_opened(id, None) {
                shape
            } else {
                Shape::Undecided
            };
        }
        // A written marker breaks a static path. The normalized lone
        // row still matters for a possible reference if a module can
        // change its signature. An Algorithm link has its own rule.
        let mut path = n;
        if !matches!(view, View::Completed)
            && let Some(first) = scopes.level(id).written.get(0)
        {
            path = first.value;
        }
        if !super::referring(arena.expr(n).term) {
            Shape::Own
        } else if open && (super::static_path(arena, path) || self.algorithm(arena, n)) {
            Shape::Reference
        } else if signature(arena, scopes, site, found) {
            Shape::Own
        } else {
            Shape::Undecided
        }
    }

    /// Whether a module replaces a declaration on selection. As written, a
    /// marked `load` is an ordinary call. Without its marker it is not.
    #[expect(clippy::get_first, reason = "K2: pinned extraction models slice.get")]
    fn loads(&self, arena: &Graph, scopes: &Scopes, id: Instance, view: View) -> bool {
        let level = scopes.level(id);
        let name = arena.property(self.prelude.directive).name;
        let mut found = false;
        if let Some(super::Ingress::Member(m)) = level.ingress {
            found = crate::modules::holder(arena, m, name);
        }
        if matches!(view, View::Written | View::ClosedMiss)
            && let Some(row) = level.written.get(0)
        {
            found = found && crate::modules::directive(arena, name, row.value).is_some();
        }
        found
    }

    #[expect(
        clippy::question_mark,
        reason = "K2: propagation stays explicit for the extraction"
    )]
    fn written(
        &self,
        arena: &Graph,
        scopes: &Scopes,
        site: Instance,
        first: Place,
        unused: bool,
        view: View,
    ) -> Option<Place> {
        let mut found = first;
        let mut seen = Index::new();
        loop {
            let current = found.body;
            let b = arena.body(current);
            if b.module.is_some() {
                return None;
            }
            if self.loads(arena, scopes, current, view) {
                return None;
            }
            match self.shape(arena, scopes, site, found, view) {
                Shape::Own => return Some(found),
                Shape::Undecided => return None,
                Shape::Reference => {}
            }
            if (!unused && held(arena, scopes, site, found.at)) || !seen.insert(current.0, 0, ()) {
                return None;
            }
            let Some(head) = self.lone(current) else {
                return None;
            };
            let Resolution::Direct(m) = self.reference(head).resolution else {
                return None;
            };
            if m.0 == self.prelude.directive.0 {
                return None;
            }
            found = Place::member(arena, m);
        }
    }

    #[expect(
        clippy::question_mark,
        reason = "K2: propagation stays explicit for the extraction"
    )]
    pub(super) fn completed_structure(
        &self,
        arena: &Graph,
        scopes: &Scopes,
        id: Instance,
    ) -> Option<Instance> {
        let first = Place::block(scopes, id);
        let unused = scopes.independent(id);
        let Some(end) = self.written(arena, scopes, id, first, unused, View::Completed) else {
            return None;
        };
        Some(end.body)
    }

    fn fixed(
        &self,
        arena: &Graph,
        scopes: &Scopes,
        site: Instance,
        path: Node,
        question: Question,
    ) -> bool {
        if scopes.level(site).region == 0 {
            return true;
        }
        let unused = scopes.independent(site);
        let target = !matches!(question, Question::Receiver | Question::ClosedMiss);
        let view = match question {
            Question::Target | Question::Missing => View::Completed,
            Question::Declaration => View::Detected,
            Question::Receiver | Question::Opened => View::Written,
            Question::ClosedMiss => View::ClosedMiss,
        };
        let mut steps = Pending::new();
        let mut head = plain(arena, path);
        while let Term::Dot {
            receiver,
            member,
            arguments: None,
            ..
        } = arena.expr(head).term
        {
            steps.push(member);
            head = plain(arena, receiver);
        }
        #[expect(
            clippy::wildcard_enum_match_arm,
            reason = "every other head can read a module"
        )]
        let mut current = match arena.expr(head).term {
            Term::Read(name) => match self.reference(head).resolution {
                Resolution::Direct(m) => Place::member(arena, m),
                // The head of a target does not see the inputs of the
                // program. A name that is one of them is no fixed miss.
                Resolution::Missing => {
                    return matches!(
                        question,
                        Question::Opened | Question::Target | Question::Missing
                    ) && !matches!(
                        scopes.select(site, name, Chain::Lexical),
                        Some(Declaration::Parameter(..))
                    );
                }
                Resolution::Unused
                | Resolution::Pending
                | Resolution::Present
                | Resolution::Parameter(_)
                | Resolution::Opened(..)
                | Resolution::Ambiguous(_) => return false,
            },
            Term::Block(id) => Place::block(scopes, id),
            Term::Number(_) | Term::Boolean(_) | Term::Text(..) => {
                return !target && head.0 == path.0;
            }
            _ => return false,
        };
        let mut next = take_step(&mut steps);
        let mut stopped = None;
        // Validation describes no provider after the step that fails. The
        // written text must still fix where the rest of the path leads.
        let mut described = true;
        while let Some(member) = next {
            if let Some(provider) = self.written(arena, scopes, site, current, unused, view) {
                if described && hidden(arena, scopes, view, provider) {
                    stopped = Some(false);
                } else if let Some(m) = scopes.member(provider.body, member) {
                    described = described
                        && (!matches!(question, Question::Missing)
                            || self
                                .public_member(arena, scopes, provider.body, member)
                                .is_some());
                    current = Place::member(arena, m);
                } else {
                    stopped = Some(target);
                }
            } else {
                stopped = Some(false);
            }
            next = if stopped.is_none() {
                take_step(&mut steps)
            } else {
                None
            };
        }
        if let Some(answer) = stopped {
            return answer;
        }
        let Some(end) = self.written(arena, scopes, site, current, unused, view) else {
            return false;
        };
        !(described && hidden(arena, scopes, view, end))
            && (!matches!(question, Question::Declaration | Question::Target)
                || signature(arena, scopes, site, end))
    }

    pub(crate) fn fixed_declaration(
        &self,
        arena: &Graph,
        scopes: &Scopes,
        site: Instance,
        path: Node,
        bindings: bool,
    ) -> bool {
        if scopes.independent(site) {
            return true;
        }
        if bindings && !fixed_bindings(arena, scopes, site) {
            return false;
        }
        self.fixed(arena, scopes, site, path, Question::Declaration)
    }

    pub(super) fn load_value(&self, arena: &Graph, scopes: &Scopes, id: Instance) -> bool {
        self.loads(arena, scopes, id, View::Written)
    }

    /// Promotion needs an occurrence of this name in the owner's own
    /// rows. A name already supplied by two fixed providers cannot be
    /// promoted at their level or inside it. A more distant owner may
    /// still gain it and take precedence over both providers.
    pub(crate) fn fixed_lookup(
        &self,
        scopes: &Scopes,
        site: Instance,
        name: super::Name,
        through: Option<Instance>,
    ) -> bool {
        if !scopes.fixed_opened(site, through) {
            return false;
        }
        let mut cursor = match through {
            Some(level) => scopes.level(level).parent,
            None => Some(site),
        };
        while let Some(id) = cursor {
            let level = scopes.level(id);
            if level.region == 0 || level.fixed_list {
                return true;
            }
            if self.candidates.get(id.0, name.0).is_some() {
                return false;
            }
            cursor = level.parent;
        }
        true
    }

    /// When a name is already bound there is no lexical error to
    /// inspect. A certain miss still uses the same receiver evidence
    /// to retain the parameter, even if another use is provisional.
    pub(super) fn retains_input(
        &self,
        arena: &Graph,
        scopes: &Scopes,
        site: Instance,
        receiver: Node,
        route: Route,
    ) -> bool {
        matches!(route, Route::Extension(Miss::Always))
            && self.fixed(arena, scopes, site, receiver, Question::ClosedMiss)
    }

    pub(crate) fn fixed_miss(
        &self,
        arena: &Graph,
        scopes: &Scopes,
        site: Instance,
        edge: Option<Node>,
    ) -> bool {
        if let Some(n) = edge
            && let Term::Dot {
                receiver, fallback, ..
            } = arena.expr(n).term
        {
            let question = receiver_question(
                self.reference(n).route,
                self.reference(plain(arena, fallback)).resolution,
                self.prelude.directive,
            );
            return self.fixed(arena, scopes, site, receiver, question);
        }
        true
    }

    pub(crate) fn fixed_target(
        &self,
        arena: &Graph,
        scopes: &Scopes,
        site: Instance,
        path: Node,
        unresolved: bool,
    ) -> bool {
        let question = if unresolved {
            Question::Missing
        } else {
            Question::Target
        };
        self.fixed(arena, scopes, site, path, question)
    }

    fn uncertain(&self, arena: &Graph, scopes: &Scopes, id: Instance) -> bool {
        let mut i = 0usize;
        let mut known = true;
        while known && let Some(&n) = scopes.level(id).occurrences.get(i) {
            if let Some(site) = scopes.site(n)
                && matches!(site.position, Position::Open)
                && !self.fixed(arena, scopes, id, n, Question::Opened)
            {
                known = false;
            }
            i = i.saturating_add(1);
        }
        !known
    }

    pub(super) fn opened_verdicts(&self, arena: &Graph, scopes: &mut Scopes) {
        let mut i = 0usize;
        while let Some(&id) = scopes.order.get(i) {
            if scopes.level(id).region != 0
                && self.uncertain(arena, scopes, id)
                && let Some(level) = scopes.levels.get_mut(id.0)
            {
                level.uncertain_open = true;
            }
            i = i.saturating_add(1);
        }
    }
}

impl Facts {
    // The detected view of a waiting clause can contain a transparent
    // reference, even though its enclosing list will be decided again
    // on selection. Preserve the earlier, conditional miss stamps.
    pub(super) fn recover_opened(&mut self, arena: &Graph, scopes: &Scopes) {
        for &id in scopes.order.iter() {
            if !scopes.level(id).fixed_list
                && !self.summary(id).hoisted
                && self.summary(id).complete
                && matches!(self.summary(id).link, super::Link::Pending)
                && let Some(n) = self.summary(id).row
                && let Resolution::Opened(_, m) = self.reference(n).resolution
                && !self.summary(id).has_input
            {
                let target = arena.property(m).body;
                let end = self.summary(target).endpoint;
                if matches!(end, super::Endpoint::Body(_) | super::Endpoint::Runtime(_)) {
                    self.edit(id).link = super::Link::Target(target);
                    self.set_endpoint(arena, id, n, end);
                }
            }
        }
    }
}
