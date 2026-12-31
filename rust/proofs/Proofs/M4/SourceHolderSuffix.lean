import Proofs.M4.SourceHolderLoad

/-! Native installation and the recovery slot add no assignment
holders, branches or blocks. A fresh member in the prelude names
a fresh body, so it cannot be another writer of an old holder. -/

namespace RustM4.SourceAdmission.SourceBranches.Placement

open Aeneas.Std katlang_kernel Lowering
open Access.Placement (Holder Writer)

variable {g h : graph.Graph} {root : Option graph.Instance}

def Suffix (g h : graph.Graph) : Prop :=
  h.nodes = g.nodes ∧
  (∀ (k : Nat) b, g.bodies.val.length ≤ k → h.bodies.val[k]? = some b →
    b.assignment = none ∧ b.arms.val = []) ∧
  ∀ (m : graph.Member) p, g.members.val.length ≤ m.val →
    h.members.val[m.val]? = some p → g.bodies.val.length ≤ p.body.val

theorem Located.extend (prior : Located g root) (old : Keeps g.bodies.val h.bodies.val)
    (members : Keeps g.members.val h.members.val) (suffix : Suffix g h) :
    Located h root := by
  obtain ⟨eq,new,fresh⟩ := suffix
  have before : ∀ i, Holder h i → i < g.bodies.val.length ∧ Holder g i := by
    intro i held
    rcases Nat.lt_or_ge i g.bodies.val.length with lt | ge
    · exact ⟨lt,(earlier_body old lt).2.mp held⟩
    obtain ⟨_,yes⟩ := held
    obtain ⟨a,get,tag⟩ := Option.bind_eq_some_iff.mp yes
    rw [(new i a ge get).1] at tag
    contradiction
  have back : ∀ i p, Writer h i p → Writer g i p := by
    rintro i p ⟨held,m,mem,rfl,rfl⟩
    obtain ⟨low,earlier⟩ := before _ held
    obtain ⟨j,get⟩ := List.mem_iff_getElem?.mp mem
    rcases Nat.lt_or_ge j g.members.val.length with lt | ge
    · have atJ := List.getElem?_eq_getElem lt
      have read := atJ.trans ((members _ _ atJ).symm.trans get)
      exact ⟨earlier,m,List.mem_of_getElem? read,rfl,rfl⟩
    obtain ⟨k,rfl⟩ := Lowering.address ((List.getElem?_eq_some_iff.mp get).choose.trans_le
      h.members.property)
    exact (Nat.not_le_of_lt low (fresh k m ge get)).elim
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i p written
    obtain ⟨bound,safe,unique⟩ := prior.sites.authors i p (back i p written)
    obtain ⟨later,same⟩ := earlier_body old bound
    exact ⟨later,fun held => safe (same.mp held),fun q hit => unique q (back _ _ hit)⟩
  · intro a hit b mem
    obtain ⟨k,get⟩ := List.mem_iff_getElem?.mp hit
    rcases Nat.lt_or_ge k g.bodies.val.length with lt | ge
    · have atK := List.getElem?_eq_getElem lt
      have read := atK.trans ((old _ _ atK).symm.trans get)
      exact fun held => prior.sites.arms a (List.mem_of_getElem? read) b mem (before _ held).2
    rw [(new k a ge get).2] at mem
    contradiction
  · rw [eq]
    exact fun e hit i term held => prior.sites.blocks e hit i term (before _ held).2
  intro i get
  obtain ⟨low,safe⟩ := prior.entry i get
  obtain ⟨later,same⟩ := earlier_body old low
  exact ⟨later,fun held => safe (same.mp held)⟩

theorem Located.slot {kind i} (prior : Located g root)
    (call : graph.Graph.slot g kind = .ok (i,h)) : Located h root := by
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at call
  obtain ⟨xs,push,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  refine prior.extend ?_ (fun _ _ get => get) ⟨rfl,?_,?_⟩
  · intro k b get
    change xs.val[k]? = _
    rw [Host.pushedAny push,List.getElem?_append_left (List.getElem?_eq_some_iff.mp get).choose]
    exact get
  · intro k b ge get
    change xs.val[k]? = _ at get
    rw [Host.pushedAny push,List.getElem?_append_right ge] at get
    cases List.mem_singleton.mp (List.mem_of_getElem? get)
    exact ⟨rfl,rfl⟩
  intro m p ge hit
  exact (Nat.not_le_of_lt (List.getElem?_eq_some_iff.mp hit).choose ge).elim

end RustM4.SourceAdmission.SourceBranches.Placement
