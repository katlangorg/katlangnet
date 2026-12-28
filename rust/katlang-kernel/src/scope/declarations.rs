//! Determine which written declarations can occur again after the first
//! pass. An unloaded direct directive needs a distinct provisional form
//! even when the pass leaves the directive's written expression untouched.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/evaluator-and-hosting.md#zero-argument-property-cache

use super::{Graph, Index, Instance, Name, Scopes};

impl Scopes {
    /// The bodies of the latest operation that a clause with modules holds.
    /// The program elaborates them more than once: without the modules and
    /// again for each selection. A loaded module is elaborated once.
    /// The second index has those bodies that still write a directive.
    pub(crate) fn provisional(&self, g: &Graph, directive: Name) -> (Index<()>, Index<()>) {
        let mut eligible = Index::new();
        let mut unloaded = Index::new();
        if self.earlier != 0
            && let Some(selected) = self.first()
        {
            eligible.insert(selected.0, 0, ());
        }
        for &id in self.order.iter() {
            if g.body(id).pending {
                eligible.insert(id.0, 0, ());
            }
            if eligible.get(id.0, 0).is_some() {
                self.held(g, id, directive, &mut eligible, &mut unloaded);
            }
        }
        (eligible, unloaded)
    }

    fn held(
        &self,
        g: &Graph,
        id: Instance,
        directive: Name,
        eligible: &mut Index<()>,
        unloaded: &mut Index<()>,
    ) {
        let level = self.level(id);
        for &inner in level.children.iter() {
            if g.body(inner).module.is_none() {
                eligible.insert(inner.0, 0, ());
            }
        }
        for &n in level.occurrences.iter() {
            if let Some(site) = self.site(n) {
                eligible.insert(site.container.0, 0, ());
                if crate::modules::directive(g, directive, n).is_some() {
                    unloaded.insert(site.container.0, 0, ());
                }
            }
        }
    }
}
