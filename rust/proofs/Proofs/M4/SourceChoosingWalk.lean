import Proofs.M4.SourceChoosingVisit

/-! The role walk ends. Every step replaces the top of the stack by steps
with a smaller total, and it asks at most two questions. -/

namespace RustM4.Configured.SourceChoosing

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement

variable {g : graph.Graph} {r : signature.roles.References} {R : graph.Node → Prop}

/-- Every node of the list has a tree. -/
def Stored (g : graph.Graph) (t : overlay.Map) (R : graph.Node → Prop) (l : alloc.vec.Vec graph.Node) : Prop :=
  ∀ n ∈ l.val, ∃ k, Tree g t R k n

/-- The next index of a list. -/
theorem follows (i : Usize) {n : Nat} (low : i.val < n) (small : n ≤ Usize.max) :
    (core.num.Usize.saturating_add i 1#usize).val = i.val + 1 := by
  rw [SourceReachedSettlement.Agreed.one_more]
  omega

theorem walk_loop_runs (w : World g r.scopes r.facts r.map R) (q : Lists g) (b : Nat) :
    ∀ (c : signature.Selection) (xs : List signature.roles.Step) (x : walk.Pending signature.roles.Step)
      (l : alloc.vec.Vec graph.Node) (m : budget.Meter), Good g c → Todo g r.map R b xs → RustM4.Stack x xs →
      Stored g r.map R l → c.gates.entries.val.length + b < Usize.max → l.val.length + b ≤ Usize.max →
      signature.roles.Selection.walk_loop x c g r.scopes r.facts r.map l m ⦃ d o v => Good g d ∧ Kin c d ∧
        Later m v ∧ Stored g r.map R o ∧ d.gates.entries.val.length ≤ c.gates.entries.val.length + b ∧
        o.val.length ≤ l.val.length + b ⦄ := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    intro c xs x l m good todo stack stored room space
    rw [signature.roles.Selection.walk_loop.eq_def]
    cases todo with
    | nil =>
      rw [RustM4.Stack.nil stack,bind_ok]
      exact returns rfl ⟨good,.refl c,.refl m,stored,by omega,by omega⟩
    | @visit n role a cost b rest tree eq more =>
      obtain ⟨x1,pop,stack1⟩ := RustM4.Stack.pop stack
      rw [pop,bind_ok]
      simp only [uncurry_apply_pair]
      have pos := tree.pos
      obtain ⟨l1,push,grown⟩ := RustM2.push l n (by omega)
      rw [push,bind_ok]
      step with visit_runs w q good tree more stack1 (by omega) role m as ⟨d,z,v,ok,kin,later,ys,j,todo1,pile,less,asked⟩
      have stored1 : Stored g r.map R l1 := by
        intro y mem
        rw [grown,List.mem_append,List.mem_singleton] at mem
        rcases mem with old | rfl
        · exact stored y old
        · exact ⟨_,tree⟩
      have size : l1.val.length = l.val.length + 1 := by rw [grown]; simp
      step with ih j (by omega) d ys z l1 v ok todo1 pile stored1 (by omega) (by omega)
        as ⟨d',o,v',ok',kin',later',stored',asked',size'⟩
      exact ⟨ok',kin.trans kin',later.trans later',stored',by omega,by omega⟩
    | @children n e es i a b rest read parts small trees more =>
      obtain ⟨x1,pop,stack1⟩ := RustM4.Stack.pop stack
      rw [pop,bind_ok]
      simp only [uncurry_apply_pair]
      have get : graph.Graph.expr g n = .ok e := (Admit.expr_iff ..).mpr read
      rw [get,bind_ok]
      have few := more.length
      step with child_runs parts i as ⟨o,same⟩
      cases o with
      | none =>
        step with ih b (by omega) c rest x1 l m good more stack1 stored (by omega) (by omega)
          as ⟨d',o,v',ok',kin',later',stored',asked',size'⟩
        exact ⟨ok',kin',later',stored',by omega,by omega⟩
      | some p =>
        obtain ⟨child,k⟩ := p
        have low : i.val < (es.map Prod.fst).length := (List.getElem?_eq_some_iff.mp same.symm).1
        have next := follows i low (by simpa using small)
        have split : (es.map Prod.fst).drop i.val = child :: (es.map Prod.fst).drop (i.val+1) := by
          obtain ⟨_,eq⟩ := List.getElem?_eq_some_iff.mp same.symm
          rw [List.drop_eq_getElem_cons low,eq]
        rw [split] at trees
        obtain ⟨a₁,a₂,head,tail,sum⟩ := trees.uncons
        have pos := head.pos
        simp only [lift,bind_ok,uncurry_apply_pair]
        have todo1 : Todo g r.map R (1+4*a₂+b)
            (.Children n (core.num.Usize.saturating_add i 1#usize)::rest) :=
          .children read parts small (by rw [next]; exact tail) more
        step with stacked stack1 (by omega) as ⟨x2,pile⟩
        step with stacked pile (by simp only [List.length_cons]; omega) as ⟨x3,pile'⟩
        step with ih (4*a₁-1+(1+4*a₂+b)) (by omega) c _ x3 l m good (.visit head (by omega) todo1) pile'
          stored (by omega) (by omega) as ⟨d',o,v',ok',kin',later',stored',asked',size'⟩
        exact ⟨ok',kin',later',stored',by omega,by omega⟩
    | @slot k v i arg a b rest read trees more =>
      obtain ⟨x1,pop,stack1⟩ := RustM4.Stack.pop stack
      rw [pop,bind_ok]
      simp only [uncurry_apply_pair]
      have few := more.length
      step with rows_low (List.getElem?_eq_some_iff.mp read).1 as ⟨u,ws,items,eq⟩
      have same : u.val = v.val := by rw [read] at items; cases items; exact eq
      step with fetched as ⟨o,at_i⟩
      cases o with
      | none =>
        step with ih b (by omega) c rest x1 l m good more stack1 stored (by omega) (by omega)
          as ⟨d',o,v',ok',kin',later',stored',asked',size'⟩
        exact ⟨ok',kin',later',stored',by omega,by omega⟩
      | some n =>
        rw [same] at at_i
        have low : i.val < v.val.length := (List.getElem?_eq_some_iff.mp at_i.symm).1
        have next := follows i low v.property
        have split : v.val.drop i.val = n :: v.val.drop (i.val+1) := by
          obtain ⟨_,eq⟩ := List.getElem?_eq_some_iff.mp at_i.symm
          rw [List.drop_eq_getElem_cons low,eq]
        rw [split] at trees
        obtain ⟨a₁,a₂,head,tail,sum⟩ := trees.uncons
        have pos := head.pos
        dsimp only
        step with position_runs as ⟨known⟩
        step with role_runs as ⟨mode⟩
        refine via (fun p => Good g p.1 ∧ Kin c p.1 ∧ Later m p.2.1 ∧
          p.1.gates.entries.val.length ≤ c.gates.entries.val.length + 1) ?_ ?_
        · split
          · step with breaks_runs w q good head.kept (by omega) mode m as ⟨bad,d,z,ok,kin,later,more⟩
            exact ⟨ok,kin,later,more⟩
          · exact returns (x := (c,m,false)) rfl ⟨good,.refl c,.refl m,by simp⟩
        rintro ⟨d,z,sure⟩ ⟨ok,kin,later,asked⟩
        simp only [lift,bind_ok,uncurry_apply_pair] at ok kin later asked ⊢
        step with arguments_runs as ⟨arg'⟩
        have todo1 : Todo g r.map R (1+4*a₂+b)
            (.Slot k (core.num.Usize.saturating_add i 1#usize) arg'::rest) :=
          .slot read (by rw [next]; exact tail) more
        step with stacked stack1 (by omega) as ⟨x2,pile⟩
        step with stacked pile (by simp only [List.length_cons]; omega) as ⟨x3,pile'⟩
        step with ih (4*a₁-1+(1+4*a₂+b)) (by omega) d _ x3 l z ok (.visit head (by omega) todo1) pile'
          stored (by omega) (by omega) as ⟨d',o,v',ok',kin',later',stored',asked',size'⟩
        exact ⟨ok',kin.trans kin',later.trans later',stored',by omega,by omega⟩

/-- One walk from an expression with a tree. -/
theorem walk_runs (w : World g r.scopes r.facts r.map R) (q : Lists g) {c : signature.Selection}
    (good : Good g c) {n : graph.Node} {k : Nat} (tree : Tree g r.map R k n) (role : signature.Role)
    {l : alloc.vec.Vec graph.Node} (stored : Stored g r.map R l)
    (room : c.gates.entries.val.length + 4 * k ≤ Usize.max) (space : l.val.length + 4 * k ≤ Usize.max)
    (m : budget.Meter) :
    signature.roles.Selection.walk c g r (n,role) l m ⦃ d o v => Good g d ∧ Kin c d ∧ Later m v ∧
      Stored g r.map R o ∧ d.gates.entries.val.length + 1 ≤ c.gates.entries.val.length + 4 * k ∧
      o.val.length + 1 ≤ l.val.length + 4 * k ⦄ := by
  have pos := tree.pos
  obtain ⟨x,start,empty⟩ := RustM4.Stack.fresh signature.roles.Step
  unfold signature.roles.Selection.walk
  rw [start,bind_ok]
  simp only [uncurry_apply_pair]
  step with stacked empty (by simp only [List.length_nil]; scalar_tac) as ⟨y,one⟩
  step with walk_loop_runs w q (4*k-1+0) c _ y l m good (.visit tree (by omega) .nil) one stored
    (by omega) (by omega) as ⟨d,o,v,ok,kin,later,stored',asked,size⟩
  exact ⟨ok,kin,later,stored',by omega,by omega⟩

attribute [scoped step] walk_runs

end RustM4.Configured.SourceChoosing
