import Proofs.M4.SourceWriterOrigins
import Proofs.M4.ScopeAddresses

/-! Source arms and blocks point outside the deconstruction holders.
An append may add holders at later addresses, so transport the old
exclusions using the actual bounds on earlier destinations. -/

namespace RustM4.SourceAdmission.SourceBranches.Placement

open Aeneas.Std katlang_kernel Lowering ParserRoom Structural
open Access.Placement (Holder Writer Authors)
open Configured.Absent

structure Sites (g : graph.Graph) : Prop where
  authors : Authors g
  arms : ∀ a ∈ g.bodies.val, ∀ b ∈ a.arms.val, ¬Holder g b.body.val
  blocks : ∀ e ∈ g.nodes.val, ∀ i, e.term = .Block i → ¬Holder g i.val

variable {g h : graph.Graph} {d : raw.Document} {unit : graph.Unit}

def Blocks (g h : graph.Graph) (a : raw.Tree) (r : lower.Region) : Prop :=
  ∀ e ∈ h.nodes.val, ∀ i, e.term = .Block i →
    (∃ old ∈ g.nodes.val, old.term = .Block i) ∨
    (∃ x : raw.Body, Shells.Free a x.val ∧ Edge r.bodies x i) ∨
    g.bodies.val.length + a.bodies.val.length ≤ i.val

def Origins (g h : graph.Graph) (a : raw.Tree) (r : lower.Region) : Prop :=
  (∀ b ∈ h.bodies.val, ∀ c ∈ b.arms.val,
    (∃ old ∈ g.bodies.val, c ∈ old.arms.val) ∨
      ∃ x : raw.Body, Shells.Free a x.val ∧ Edge r.bodies x c.body) ∧
  Blocks g h a r

theorem Clear.excludes {r : lower.Region} {a : raw.Tree} {i : graph.Instance}
    (clear : Clear r a h)
    (fresh : ∃ x : raw.Body, Shells.Free a x.val ∧ Edge r.bodies x i) :
    ¬Holder h i.val := by
  obtain ⟨x,free,edge⟩ := fresh
  obtain ⟨b,read,blank⟩ := clear x i free edge
  simp [Holder,read,blank]

theorem Earlier.from_edges (sound : Wiring.Sound g) (edges : Ownership.Edges g)
    (stay : SourceImage.Preserved g h) : Earlier g h := by
  refine ⟨stay.2.1,stay.2.2.1,sound.members,fun v seen b atV =>
    ((sound.bodies v seen).arms b atV).1,?_⟩
  intro old seen i term
  obtain ⟨k,get⟩ := List.mem_iff_getElem?.mp seen
  obtain ⟨j,rfl⟩ := Lowering.address ((List.getElem?_eq_some_iff.mp get).choose.trans_le
    g.nodes.property)
  obtain ⟨_,_,ok⟩ := Ownership.node_links (n := j) edges get
  rw [term] at ok
  exact ok.inside (bare (.Body i)) List.mem_cons_self

theorem Sites.append (prior : Sites g) (stay : Earlier g h)
    (links : Shells.Links d.tree)
    (clear : Clear (baseOf unit g) d.tree h) (later : Generated g h d.tree)
    (sources : Sources g h d.tree (baseOf unit g))
    (origins : Origins g h d.tree (baseOf unit g)) : Sites h := by
  refine ⟨append_authors stay prior.authors links clear later sources,?_,?_⟩
  · intro a mem b hit
    rcases origins.1 a mem b hit with ⟨v,seen,atV⟩ | fresh
    · have low := stay.arms v seen b atV
      exact fun held => prior.arms v seen b atV ((earlier_body stay.bodies low).2.mp held)
    exact clear.excludes fresh
  intro e mem i eq
  rcases origins.2 e mem i eq with ⟨old,seen,term⟩ | fresh | high
  · have low := stay.blocks old seen i term
    exact fun held => prior.blocks old seen i term ((earlier_body stay.bodies low).2.mp held)
  · exact clear.excludes fresh
  exact later _ high

end RustM4.SourceAdmission.SourceBranches.Placement
