import Proofs.M4.ShellFresh
import Proofs.M4.ShellPlacement

/-! Publishing a holder takes its fresh address out of ordinary use.
Every older block, property and branch keeps its address, including
records that have become unreachable after syntax recovery. -/

namespace RustM4.ParserRoom.Shells

open Aeneas.Std katlang_kernel RustM3 parser

variable {a b c : raw.Tree} {i j : raw.Body} {x : raw.Declaration}

theorem Placed.pass (p : Placed a b i x) (no : cell x = [])
    (safe : Ready a → Member a x) : Advance a b := by
  have order := p.order
  rw [no,List.nil_append] at order
  have free : Carries a b := by
    intro k h
    exact ⟨by rw [p.size];exact h.1,fun mem => h.2 (order.mem_iff.mp mem)⟩
  refine ⟨?_,free⟩
  intro old
  have ok := old.1
  refine ⟨⟨order.nodup_iff.mpr ok.unique,?_,?_,?_,?_,?_⟩,by rw [p.size];exact old.2⟩
  · rw [p.size]
    exact fun k mem => ok.inside k (order.mem_iff.mp mem)
  · intro k mem t hit
    obtain ⟨s,get,eq⟩ := p.atIndex _ _ hit
    have empty := ok.empty k (order.mem_iff.mp mem) s get
    unfold held at empty ⊢
    rw [eq,List.flatMap_append,empty]
    split <;> simp [no]
  · intro s seen d mem
    apply free.member
    rcases p.prior seen mem with rfl | ⟨u,prev,item⟩
    · exact safe old
    exact ok.props _ prev _ item
  · rw [p.nodes];exact fun e h => free.form (ok.blocks e h)
  · rw [p.groups];exact fun g h c m => free _ (ok.arms g h c m)

theorem Fresh.assign {p q r} (f : Fresh a b j)
    (call : raw.Tree.declare b i (.Assignment p q r j) = .ok c)
    (owner : Free a i.val) : Advance a c := by
  have add := placed call
  have order : (cells c).Perm (j.val :: cells a) := by
    have h := add.order
    rw [f.saved] at h
    exact h
  have size : c.bodies.val.length = j.val + 1 := add.size.trans f.size
  have free : Carries a c := by
    intro k h
    have lt : k < j.val := by rw [f.pos];exact h.1
    refine ⟨by rw [size];omega,fun m => ?_⟩
    exact (List.mem_cons.mp (order.mem_iff.mp m)).elim (Nat.ne_of_lt lt) h.2
  refine ⟨?_,free⟩
  rintro h
  have ok := (f.step.valid h).1
  have unoccupied := f.free h
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,by rw [size];omega⟩
  · rw [order.nodup_iff]
    exact List.nodup_cons.mpr ⟨by rw [←f.saved];exact unoccupied.2,h.1.unique⟩
  · intro k mem
    rw [size,f.pos]
    rcases List.mem_cons.mp (order.mem_iff.mp mem) with same | old
    · rw [same,f.pos];exact ⟨h.2,Nat.lt_succ_self _⟩
    have bound := h.1.inside _ old
    exact ⟨bound.1,by omega⟩
  · intro k mem t hit
    obtain ⟨s,get,eq⟩ := add.atIndex _ _ hit
    have skip : k ≠ i.val := fun same => (free _ owner).2 (same ▸ mem)
    rw [ite_eq_right skip,List.append_nil] at eq
    unfold held
    rw [eq]
    rcases List.mem_cons.mp (order.mem_iff.mp mem) with same | old
    · subst k;exact f.blank s get
    exact ok.empty k (by rwa [f.saved]) s get
  · intro s seen d mem
    rcases add.prior seen mem with same | ⟨u,prev,item⟩
    · subst d;intro _ _ _ _ eq;cases eq
    obtain ⟨t,earlier,decl⟩ := f.origin u prev d item
    exact free.member (h.1.props _ earlier _ decl)
  · rw [add.nodes,f.nodes]
    exact fun e mem => free.form (h.1.blocks _ mem)
  · rw [add.groups,f.groups]
    exact fun g mem arm inGroup => free _ (h.1.arms g mem arm inGroup)

end RustM4.ParserRoom.Shells
