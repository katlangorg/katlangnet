//! Q7 and D1. A definite extension on a marked call is the written
//! call with a spread first argument. The declaration is the one
//! supplied by Q3, including transparent references and carriers.
//! conformance: hunt-lifting-dot-call-order-receiver-member-arguments.
//!
//! [law](https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/sequences-lists-and-calls.md#declaration-level-output-spreading)

use super::{
    Facts, Graph, Ingress, Instance, Member, Miss, Namespace, Node, Route, Scopes, Term, fallback,
    plain,
};

impl Facts {
    pub(crate) fn declaration(&self, scopes: &Scopes, selected: Namespace) -> Option<Member> {
        if let Namespace::Known(id) = selected
            && let Some(Ingress::Member(m)) = scopes.level(id).ingress
        {
            return Some(m);
        }
        None
    }

    /// The name or path whose callable a written call invokes.
    pub(crate) fn invoked(&self, arena: &Graph, call: Node) -> Option<Node> {
        let n = plain(arena, call);
        match arena.expr(n).term {
            Term::Call(function, _) => {
                let f = plain(arena, function);
                if matches!(
                    arena.expr(f).term,
                    Term::Read(_)
                        | Term::Dot {
                            arguments: None,
                            ..
                        }
                ) {
                    Some(f)
                } else {
                    None
                }
            }
            Term::Dot {
                fallback: lexical,
                arguments,
                ..
            } => match self.reference(n).route {
                Route::Declared(_) if arguments.is_some() => Some(n),
                Route::Extension(Miss::Always) => Some(plain(arena, lexical)),
                Route::Pending
                | Route::Extension(Miss::May)
                | Route::Intrinsic(..)
                | Route::BranchOnly(_)
                | Route::Declared(_)
                | Route::Failure => None,
            },
            Term::Read(_)
            | Term::Parameter(_)
            | Term::Grace(..)
            | Term::Block(_)
            | Term::Number(_)
            | Term::Text(..)
            | Term::Boolean(_)
            | Term::Empty
            | Term::Hole
            | Term::Capture(_)
            | Term::List(_)
            | Term::Select(..)
            | Term::Spread(..)
            | Term::Unary(..)
            | Term::Binary(..)
            | Term::Comparison(..) => None,
        }
    }

    /// The structure of an invoked name or path. A member call keeps its
    /// own arguments, so its receiver fact is not that of the member.
    pub(crate) fn callee_structure(&self, arena: &Graph, callee: Node) -> Namespace {
        if matches!(
            arena.expr(callee).term,
            Term::Dot {
                arguments: Some(_),
                ..
            }
        ) {
            if let Route::Declared(m) = self.reference(callee).route {
                self.summary(arena.property(m).body).surface
            } else {
                Namespace::Value
            }
        } else {
            self.reference(callee).receiver
        }
    }

    fn call_structure(&self, arena: &Graph, call: Node) -> Namespace {
        if let Some(callee) = self.invoked(arena, call) {
            self.callee_structure(arena, callee)
        } else {
            Namespace::Value
        }
    }

    fn spreading(&self, arena: &Graph, scopes: &Scopes, n: Node) -> Option<Member> {
        if let Term::Dot { receiver, .. } = arena.expr(n).term
            // An open target has no call to lower. It only navigates.
            && matches!(scopes.site(n), Some(site) if !site.in_open)
            && matches!(self.reference(n).route, Route::Extension(Miss::Always))
            && let Some(m) = self.declaration(scopes, self.call_structure(arena, receiver))
            && arena.property(m).marker.is_some()
        {
            return Some(m);
        }
        None
    }

    /// Whether nothing decides if the receiver of an edge spreads. Such an
    /// edge can still be a call or a step.
    fn unsure(&self, arena: &Graph, scopes: &Scopes, n: Node) -> bool {
        let Term::Dot {
            receiver, member, ..
        } = arena.expr(n).term
        else {
            return false;
        };
        if self.intrinsic(member).is_some()
            || !matches!(scopes.site(n), Some(site) if !site.in_open)
        {
            return false;
        }
        let call = plain(arena, receiver);
        let step = matches!(arena.expr(call).term, Term::Dot { .. });
        if !step && !matches!(arena.expr(call).term, Term::Call(..)) {
            return false;
        }
        match self.reference(n).route {
            Route::Pending => true,
            Route::Extension(Miss::Always) => {
                (step && matches!(self.reference(call).route, Route::Pending))
                    || matches!(self.call_structure(arena, call), Namespace::Pending)
            }
            Route::Extension(Miss::May)
            | Route::Declared(_)
            | Route::BranchOnly(_)
            | Route::Intrinsic(..)
            | Route::Failure => false,
        }
    }

    /// The callee an edge puts in front of its receiver. A guess reads an
    /// unsure edge as the call.
    fn leading(&self, arena: &Graph, scopes: &Scopes, n: Node, guess: bool) -> Option<Node> {
        if let Term::Dot {
            fallback: lexical, ..
        } = arena.expr(n).term
            && (self.reference(n).lowered.is_some() || (guess && self.unsure(arena, scopes, n)))
        {
            return Some(plain(arena, lexical));
        }
        None
    }

    /// The occurrences of a body in the order that detection reads them.
    pub(super) fn arranged(
        &self,
        arena: &Graph,
        scopes: &Scopes,
        id: Instance,
        guess: bool,
    ) -> Vec<Node> {
        let mut order = Vec::new();
        for &n in scopes.level(id).occurrences.iter() {
            if let Term::Read(_) = arena.expr(n).term
                && let Some(dot) = fallback(arena, scopes, n)
                && self.leading(arena, scopes, dot, guess).is_some()
            {
                continue;
            }
            order.push(n);
            if let Some(callee) = self.leading(arena, scopes, n, guess) {
                order.push(callee);
            }
        }
        order
    }

    fn order(&mut self, arena: &Graph, scopes: &Scopes, id: Instance) {
        for &n in scopes.level(id).occurrences.iter() {
            if let Some(m) = self.spreading(arena, scopes, n) {
                self.at(n).lowered = Some(m);
            }
        }
        self.edit(id).detected = self.arranged(arena, scopes, id, false);
        // An earlier guarded occurrence can become effective after a
        // later unconditional vote has already settled membership.
        if self.summary(id).inferred {
            self.reorder_inputs(arena, scopes, id);
        }
    }

    pub(super) fn order_inputs(&mut self, arena: &Graph, scopes: &mut Scopes) {
        for &id in scopes.order.iter() {
            for &m in arena.body(id).properties.iter() {
                if arena.property(m).marker.is_some() {
                    self.spreads = true;
                }
            }
        }
        for &id in scopes.order.iter() {
            self.order(arena, scopes, id);
        }
        // Replace the Q6 bindings with the same ones at their final
        // occurrence origins. Membership never changes in Q7.
        let mut i = 0usize;
        while let Some(&id) = scopes.order.get(i) {
            self.publish_inputs(arena, scopes, id);
            i = i.saturating_add(1);
        }
    }
}
