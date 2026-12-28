import Proofs.M4.Frames

/-! The owner slot and the member table gain exactly one edge to the
same property. The incoming bounds also cover repeated declarations.
Duplicate-name checking occurs later, at the admission boundary. -/

namespace RustM4.Lowering

open Aeneas.Std katlang_kernel RustM2

def Counted (g : graph.Graph) : Prop :=
  ∀ (i : graph.Instance) a, g.bodies.val[i.val]? = some a →
    a.properties.val.length ≤ g.members.val.length

variable {g h : graph.Graph} {p : graph.Property} {m : graph.Member} {a : graph.Algorithm}

theorem one_property (added : Declares g h p m a) : Property h m p := by
  obtain ⟨v,read,eq⟩ := added.owner
  exact ⟨by simp [added.members,added.key],_,read,by simp [eq]⟩

theorem Declares.preserves (added : Declares g h p m a)
    (read : g.bodies.val[p.owner.val]? = some a) (count : Counted g) :
    Retains g h ∧ Unchanged g h [] ∧ Counted h := by
  obtain ⟨v,placed,eq⟩ := added.owner
  have move : ∀ (i : graph.Instance) b, g.bodies.val[i.val]? = some b →
      ∃ c, h.bodies.val[i.val]? = some c ∧ Retained b c ∧ SameHead b c := by
    intro i b hit
    by_cases ne : i = p.owner
    · subst i
      cases Option.some.inj (read.symm.trans hit)
      exact ⟨_,placed,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,by simp [eq];grind⟩,rfl,rfl,rfl⟩
    exact ⟨b,(added.other i ne).trans hit,Retained.refl _,SameHead.refl _⟩
  have frame := added.frame
  refine ⟨⟨by rw [frame];exact Words.Embeds.refl _,by rw [frame];exact Keeps.refl _,
    by rw [frame];exact Keeps.refl _,by rw [frame];exact Keeps.refl _,
    by rw [frame];exact Keeps.refl _,Keeps.append [p] added.members,added.length.ge,?_⟩,?_,?_⟩
  · intro i b get
    obtain ⟨c,seen,old,_⟩ := move i b get
    exact ⟨c,seen,old⟩
  · intro i b get _
    obtain ⟨c,seen,_,old⟩ := move i b get
    exact ⟨c,seen,old⟩
  · intro i b get
    by_cases ne : i = p.owner
    · subst i
      cases Option.some.inj (get.symm.trans placed)
      simpa [added.members,eq] using count _ _ read
    rw [added.other _ ne] at get
    have := count _ _ get
    simp [added.members]
    omega

theorem renameTable {w : graph.Names} (e : Words.Embeds g.names w) :
    Retains g {g with names := w} ∧ Unchanged g {g with names := w} [] :=
  ⟨⟨e,Keeps.refl _,Keeps.refl _,Keeps.refl _,Keeps.refl _,Keeps.refl _,
    le_rfl,fun _ _ read => ⟨_,read,Retained.refl _⟩⟩,Unchanged.refl _⟩

structure Published (g h : graph.Graph) (p : graph.Property) : Prop where
  property : ∃ (m : graph.Member), m.val = g.members.val.length ∧ Property h m p
  keeps : Retains g h
  steady : Unchanged g h []
  relation : Counted h
  members : h.members.val = g.members.val ++ [p]
  length : h.bodies.val.length = g.bodies.val.length
  fresh : h.next_identity = g.next_identity
  names : h.names = g.names
  tables : h.nodes = g.nodes ∧ h.rows = g.rows ∧ h.patterns = g.patterns

theorem publish (p : graph.Property) (owner : p.owner.val < g.bodies.val.length)
    (count : Counted g) (room : g.members.val.length < Usize.max) :
    ∃ m h, graph.Graph.declare g p = .ok (m,h) ∧ Published g h p := by
  have read := List.getElem?_eq_getElem owner
  obtain ⟨m,h,run,added⟩ := declare (p := p) read room ((count _ _ read).trans_lt room)
  obtain ⟨keep,steady,ok⟩ := added.preserves read count
  exact ⟨m,h,run,⟨m,added.key,one_property added⟩,keep,steady,ok,added.members,added.length,
    by rw [added.frame],by rw [added.frame],by rw [added.frame];exact ⟨rfl,rfl,rfl⟩⟩

end RustM4.Lowering
