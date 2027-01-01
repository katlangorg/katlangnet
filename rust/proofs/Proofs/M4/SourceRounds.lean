import Proofs.M4.SourceRoundsSearch

/-! Classifications and the search over classes return. They only add
parameter lists, and the answers they leave are stored lists. The composition
and the comparison of lists are the two named premises. -/

namespace RustM4.Configured.SourceRounds

open Aeneas Aeneas.Std Result katlang_kernel SourceChoosing

variable {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {t : overlay.Map}
  {R : graph.Node → Prop} {y : signature.System} {M N P : Nat} {r : signature.rounds.Reading}
  {m : budget.Meter} {d : signature.components.Domain} {ks : Slice signature.Key}

/-- A group starts from the first list of the graph, so the graph needs one.
`first_list` finds it when the group has a key. -/
theorem reading_component_runs (compose : Composing) (compare : Comparing) (w : World g s f t R)
    (fits : Fit g y) (room : Space g y M N P) (shelf : Shelf g M N) (cap : Cap P g m) (cells : Cells g y r)
    (all : ∀ k ∈ ks.val, k.val < y.equations.val.length) (recursive : Bool)
    (first : 0 < g.patterns.val.length) :
    signature.rounds.Reading.component r g s y ks recursive m ⦃ q h t => Solved M N P y g m h q t ⦄ :=
  component_runs compose compare ⟨w,fits,room,shelf,cap,cells⟩ all first recursive

theorem reading_classify_runs (compose : Composing) (compare : Comparing) (w : World g s f t R)
    (fits : Fit g y) (room : Space g y M N P) (shelf : Shelf g M N) (cap : Cap P g m) (cells : Cells g y r)
    (dom : Domained y d) :
    signature.rounds.Reading.classify r g s y d m ⦃ q h t => Solved M N P y g m h q t ⦄ :=
  classify_runs compose compare ⟨w,fits,room,shelf,cap,cells⟩ dom

theorem domain_solve_runs (compose : Composing) (compare : Comparing) (w : World g s f t R)
    (fits : Fit g y) (room : Space g y M N P) (shelf : Shelf g M N) (cap : Cap P g m) (cells : Cells g y r)
    (dom : Domained y d) (links : d.links.val.Sublist d.keys.val) :
    signature.search.Domain.solve d g s y r m ⦃ v h q t =>
      Solved M N P y g m h q t ∧ ∀ a, some a ∈ v.chosen.val → Shelved h a ⦄ :=
  solve_runs compose compare ⟨w,fits,room,shelf,cap,cells⟩ dom links

end RustM4.Configured.SourceRounds
