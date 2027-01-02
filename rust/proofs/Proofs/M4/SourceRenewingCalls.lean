import Proofs.M4.SourceRenewingForward

/-! The arguments of a forwarding body. The walks of the patterns of one list lie one after the other
in the walk of that list, so 402653184 entries are enough for all of them. -/

namespace RustM4.Configured.SourceRenewing

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open SourceScheduledRewriting
open SourceChoosing (Later)
open Patterns (Expansion Contents child Ready)

variable {K : graph.Node → Prop} {b g h k g0 p : graph.Graph} {m u v m0 : overlay.Map}
  {n : graph.Node} {Q : Nat → overlay.Origin → Prop} {x y i r c j z e P : Nat}
  {t : rewrite.Rewrites} {w : katlang_kernel.rewrite.Builder} {ps : graph.Patterns}
  {s : signature.Selection} {sc : scope.Scopes} {used : graph.Instance → Prop}
  {id : graph.Instance} {a : graph.Pattern} {d : signature.seal.Demand} {mt mt' : budget.Meter}

private theorem refused_runs (note : Booked K g t z) (q : Reached h sc used) (lists : Views h g)
    (p : State Q h x y m g i r c) (mine : used id) (low : id.val < h.bodies.val.length)
    (from_ : d.reference.val < g.nodes.val.length) (kept : K d.reference)
    (inside : d.patterns.val < h.patterns.val.length) (paid : Paid t mt P) (most : P ≤ 16777216) :
    rewrite.forward.Rewrites.refused_ordinary t g sc id d mt ⦃ _b t' m' =>
      Booked K g t' z ∧ Later mt m' ∧ Paid t' m' P ⦄ := by
  have fit := RustM3.Driver.platform
  unfold rewrite.forward.Rewrites.refused_ordinary
  have keep : ∀ (f : Bool), (Result.ok (f,t,mt)) ⦃ _b t' m' =>
      Booked K g t' z ∧ Later mt m' ∧ Paid t' m' P ⦄ := fun f => returns rfl ⟨note,.refl mt,paid⟩
  obtain ⟨l,read,run⟩ := q.level low
  rw [run,bind_ok]
  cases up : l.parent with
  | none => exact keep _
  | some parent =>
    have above := q.parents l (List.mem_of_getElem? read) parent up
    obtain ⟨a,_,run,_⟩ := body_at p low
    dsimp only
    rw [run,bind_ok]
    refine via (fun _ => True) (by cases a.kind <;> exact returns rfl trivial) fun c _ => ?_
    split
    · refine via (fun _ => True) (by
        unfold alloc.vec.Vec.is_empty
        exact returns rfl trivial) fun c _ => ?_
      split
      · split
        · exact keep _
        · obtain ⟨w,_,_,run⟩ := lists.items (q.tight id mine l read).low
          rw [run,bind_ok]
          obtain ⟨flat,run,_⟩ := finishes (flat_runs (alloc.vec.Vec.deref w) _ true 0#usize
            (by simp; rfl))
          rw [run,bind_ok]
          split
          · obtain ⟨o,run,_⟩ := finishes ((Short.mk note.ordinary.1 le_rfl).get parent d.patterns)
            rw [run,bind_ok]
            refine via (fun r : rewrite.Rewrites × budget.Meter => Booked K g r.1 z ∧ Later mt r.2 ∧
              Paid r.1 r.2 P) ?_ ?_
            · split
              · obtain ⟨⟨t1,m1⟩,run,next⟩ := finishes (ordinary_runs note q.toReaches lists above
                  inside paid most)
                exact returns run next
              · exact returns rfl ⟨note,.refl mt,paid⟩
            rintro ⟨t1,m1⟩ ⟨next,one,paid1⟩
            simp only [uncurry_apply_pair]
            dsimp only at next one paid1
            obtain ⟨o,run,known⟩ := finishes (index_runs next.ordinary.1 parent d.patterns)
            rw [run,bind_ok]
            cases o with
            | none => exact returns rfl ⟨next,one,paid1⟩
            | some index =>
              have aligned := next.ordinary.2 index (entry_mem (known index rfl))
              dsimp only
              unfold rewrite.forward.Ordinary.remaining
              obtain ⟨l1,run,short⟩ := finishes (Short.new Unit)
              rw [run]
              simp only [lift,bind_ok]
              obtain ⟨⟨count,m2⟩,run,two⟩ := finishes (remaining_runs (alloc.vec.Vec.deref w)
                (i := index.first) (i1 := index.end) aligned _ m1 l1
                (core.num.Usize.saturating_sub index.end index.first) 0#usize (by simp; rfl)
                (by simpa using short))
              rw [run,bind_ok]
              simp only [uncurry_apply_pair]
              have last := (⟨next,one.trans two,paid1.later two rfl⟩ :
                Booked K g t1 z ∧ Later mt m2 ∧ Paid t1 m2 P)
              split
              · exact returns rfl last
              · split
                · exact returns rfl last
                · obtain ⟨⟨b4,m3⟩,run,three,yes,_⟩ := finishes (charge m2 2#usize)
                  rw [run,bind_ok]
                  simp only [uncurry_apply_pair]
                  split
                  · rename_i good
                    have cost := (yes good).2
                    have : (2#usize : Usize).val = 2 := rfl
                    have paid2 := last.2.2
                    unfold Paid at paid2
                    obtain ⟨v,push,end_,sum⟩ := next.issue (f := ⟨id,.Unsupplied d
                      ⟨index.first,index.end,count⟩⟩) (by omega) ⟨by
                        rw [p.under.count]; exact low,from_⟩ (fun i eq => by
                          cases Result.ok_injective eq
                          exact kept)
                    rw [push,bind_ok]
                    exact returns rfl ⟨end_,last.2.1.trans three,by unfold Paid; omega⟩
                  · exact returns rfl ⟨next,last.2.1.trans three,last.2.2.later three rfl⟩
          · exact keep _
      · exact keep _
    · exact keep _

/-- The omissions of a walk and the storage that is left. The first omission also pays for the
problem that is stored at the end. -/
private def Owes (first : Usize) (v : alloc.vec.Vec rewrite.forward.Omission) (m : budget.Meter)
    (B : Nat) : Prop := first.val ≤ v.val.length ∧
  v.val.length + left m + (if first.val < v.val.length then 1 else 0) ≤ B

private theorem Owes.later {first : Usize} {v : alloc.vec.Vec rewrite.forward.Omission} {B : Nat}
    (a : Owes first v mt B) (after : Later mt mt') : Owes first v mt' B := by
  have := left_later after
  obtain ⟨one,two⟩ := a
  exact ⟨one,by omega⟩

private theorem arguments_loop (note : Booked K g t z) (q : Reaches h sc used) (lists : Views h g)
    (low : id.val < h.bodies.val.length) {own : rewrite.forward.Contract} (mine : Shaped own e)
    (items : Slice graph.Pattern) (kids : ∀ a ∈ items.val, Snug h a) {B : Nat} (most : B < Usize.max)
    (first : Usize) :
    ∀ (n : Nat) (v2 : alloc.vec.Vec rewrite.forward.Omission) (mt : budget.Meter)
      (missing : catalog.Catalog) (b1 : katlang_kernel.rewrite.Builder) (supplied : Bool) (i2 : Usize)
      (e : Nat) (zs : List graph.Pattern),
      i2.val + n = items.val.length → Owes first v2 mt B → Few missing i2.val → Supplied b1 e →
      Expansion h (items.val.drop i2.val) zs → e + zs.length ≤ 402653184 →
      WP.spec (katlang_kernel.rewrite.forward.Rewrites.arguments_loop t.applications t.complete t.stopped
        t.issues v2 t.ordinary t.lifted t.arranged t.calls t.bundles g sc id mt own missing b1
        supplied first items i2) fun r => Later mt r.2.1 ∧ Owes first r.1 r.2.1 B ∧
          Supplied r.2.2.1 402653184 := by
  have fit := RustM3.Driver.platform
  intro n
  induction n with
  | zero =>
    intro v2 mt missing b1 supplied i2 e zs at_ size few' sound _ room
    rw [katlang_kernel.rewrite.forward.Rewrites.arguments_loop.eq_def]
    dsimp only
    rw [ite_eq_right (by scalar_tac)]
    exact returns rfl ⟨.refl mt,size,sound.more (by omega)⟩
  | succ n ih =>
    intro v2 mt missing b1 supplied i2 e zs at_ size few' sound whole room
    have inside : i2.val < items.val.length := by omega
    have bound := items.property
    have stop := returns (P := fun r : alloc.vec.Vec rewrite.forward.Omission × budget.Meter ×
      katlang_kernel.rewrite.Builder × Bool => Later mt r.2.1 ∧ Owes first r.1 r.2.1 B ∧
        Supplied r.2.2.1 402653184) (x := (v2,mt,b1,supplied)) rfl
      ⟨.refl mt,size,sound.more (by omega)⟩
    rw [katlang_kernel.rewrite.forward.Rewrites.arguments_loop.eq_def]
    dsimp only
    split
    · split
      · obtain ⟨⟨b3,m1⟩,run,later⟩ := finishes (spends mt 1#usize)
        rw [run,bind_ok]
        simp only [uncurry_apply_pair]
        have next := next_index inside
        rw [List.drop_eq_getElem_cons inside] at whole
        have kid := kids _ (List.getElem_mem inside)
        have here := List.getElem?_eq_getElem inside
        generalize items.val[i2.val] = a at whole kid here
        cases whole with
        | @node _ _ children under rest contents tree last =>
        simp only [List.length_cons,List.length_append] at room
        refine via (fun r : alloc.vec.Vec rewrite.forward.Omission × budget.Meter ×
          catalog.Catalog × katlang_kernel.rewrite.Builder × Bool => Later m1 r.2.1 ∧ Owes first r.1 r.2.1 B ∧
            Few r.2.2.1 (i2.val+1) ∧ ∃ e', Supplied r.2.2.2.1 e' ∧ e' + rest.length ≤ 402653184)
          ?_ ?_
        · have owe := size.later later
          have keep : ∀ (f : Bool), WP.spec (Result.ok (v2,m1,missing,b1,f)) (fun r :
              alloc.vec.Vec rewrite.forward.Omission × budget.Meter ×
                catalog.Catalog × katlang_kernel.rewrite.Builder × Bool => Later m1 r.2.1 ∧
                  Owes first r.1 r.2.1 B ∧ Few r.2.2.1 (i2.val+1) ∧ ∃ e', Supplied r.2.2.2.1 e' ∧
                    e' + rest.length ≤ 402653184) :=
            fun f => returns rfl ⟨.refl m1,owe,few'.more (Nat.le_succ _),e,sound,by omega⟩
          split
          · simp only [fetch,bind_ok]
            rw [here]
            dsimp only
            obtain ⟨o,run,_⟩ := finishes (verdict_runs ((note.omit v2).noted le_rfl) q lists low kid
              mine)
            rw [run,bind_ok]
            cases o with
            | Reuse src =>
              dsimp only
              refine via (fun w => ∃ e', Supplied w e' ∧ e' + rest.length ≤ 402653184) ?_ ?_
              · split
                · rename_i c1 _
                  obtain ⟨w,run,good⟩ := finishes (supply_runs sound (by omega) c1 src 0#usize)
                  exact returns run ⟨e+1,good,by omega⟩
                all_goals exact returns rfl ⟨e,sound,by omega⟩
              exact fun w good => returns rfl ⟨.refl m1,owe,few'.more (Nat.le_succ _),good⟩
            | Structure =>
              dsimp only
              rw [children_is,bind_ok]
              refine via (fun w => ∃ e', Supplied w e' ∧ e' + rest.length ≤ 402653184) ?_ ?_
              · cases inner : child a with
                | none => exact returns rfl ⟨e,sound,by omega⟩
                | some l =>
                  unfold Contents at contents
                  rw [inner] at contents
                  obtain ⟨v0,read,rfl⟩ := contents
                  obtain ⟨w,run,good⟩ := finishes (group_runs (id := id) lists read tree sound
                    (by omega))
                  exact returns run ⟨e+under.length,good,by omega⟩
              exact fun w good => returns rfl ⟨.refl m1,owe,few'.more (Nat.le_succ _),good⟩
            | Omit => exact keep _
            | Missing bound =>
              dsimp only
              obtain ⟨key,run,_⟩ := finishes (describe_runs lists kid)
              rw [run,bind_ok]
              obtain ⟨⟨⟨_,b5⟩,q1⟩,run,few1⟩ := finishes (few'.intern key (by
                simp only [Usize.max,Usize.numBits] at *
                omega))
              rw [run,bind_ok]
              simp only [uncurry_apply_pair]
              refine via (fun r : alloc.vec.Vec rewrite.forward.Omission × budget.Meter ×
                catalog.Catalog => Later m1 r.2.1 ∧ Owes first r.1 r.2.1 B ∧
                  Few r.2.2 (i2.val+1)) ?_ ?_
              · split
                · obtain ⟨least,sum⟩ := owe
                  refine via (fun cost : Usize => (if first.val < v2.val.length then 1 else 3) ≤
                    cost.val) ?_ fun cost high => ?_
                  · split
                    · refine returns rfl ?_
                      have : (3#usize : Usize).val = 3 := rfl
                      split <;> omega
                    · rename_i ne
                      have ne' : first.val ≠ v2.val.length := fun eq => ne (by
                        apply UScalar.eq_of_val_eq
                        simpa using eq)
                      refine returns rfl ?_
                      have : (1#usize : Usize).val = 1 := rfl
                      rw [ite_eq_left (by omega)]
                      omega
                  obtain ⟨⟨b6,m3⟩,run,after,yes,_⟩ := finishes (charge m1 cost)
                  rw [run,bind_ok]
                  simp only [uncurry_apply_pair]
                  split
                  · rename_i good
                    have price := (yes good).2
                    obtain ⟨v1,push,eq⟩ := RustM2.push v2
                      (⟨i2,bound,none⟩ : rewrite.forward.Omission) (by omega)
                    rw [push,bind_ok]
                    have size1 : v1.val.length = v2.val.length + 1 := by simp [eq]
                    refine returns rfl ⟨after,⟨by dsimp only; omega,?_⟩,few1⟩
                    dsimp only
                    rw [ite_eq_left (by omega)]
                    split at high <;> split at sum <;> omega
                  · rw [bind_ok]
                    exact returns rfl ⟨after,Owes.later ⟨least,sum⟩ after,few1⟩
                · exact returns rfl ⟨.refl m1,owe,few1⟩
              rintro ⟨v6,m4,q2⟩ ⟨after,size1,few2⟩
              simp only [uncurry_apply_pair]
              exact returns rfl ⟨after,size1,few2,e,sound,by omega⟩
          · exact keep _
        rintro ⟨v4,m2,q1,w1,f1⟩ ⟨after,size1,few1,e1,good,fit1⟩
        simp only [uncurry_apply_pair,lift,bind_ok]
        dsimp only at after size1 few1 good
        obtain ⟨r,run,one,two⟩ := finishes (ih v4 m2 q1 w1 f1
          (core.num.Usize.saturating_add i2 1#usize) e1 rest (by rw [next]; omega) size1
          (by rw [next]; exact few1) good (by rw [next]; exact last) fit1)
        exact returns run ⟨(later.trans after).trans one,two⟩
      · exact stop
    · exact stop

/-- Which arguments a forwarding body supplies. -/
private theorem arguments_runs (note : Booked K g t z) (q : Reached h sc used) (lists : Views h g)
    (p : State Q h x y m g i r c) (mine : used id) (low : id.val < h.bodies.val.length)
    (from_ : d.reference.val < g.nodes.val.length) (kept : K d.reference)
    (tight : Tight h d.patterns) (paid : Paid t mt P) (most : P ≤ 16777216) :
    katlang_kernel.rewrite.forward.Rewrites.arguments t g sc id d mt ⦃ o t' m' => Booked K g t' z ∧
      Later mt m' ∧ Paid t' m' P ∧ ∀ w, o = some w → Supplied w 402653184 ⦄ := by
  have fit := RustM3.Driver.platform
  unfold katlang_kernel.rewrite.forward.Rewrites.arguments
  obtain ⟨⟨f,t1,m1⟩,run,next,one,paid1⟩ := finishes (refused_runs note q lists p mine low from_ kept
    tight.low paid most)
  rw [run,bind_ok]
  simp only [uncurry_apply_pair]
  split
  · exact returns rfl ⟨next,one,paid1,by simp⟩
  · split
    · exact returns rfl ⟨next,one,paid1,by simp⟩
    · obtain ⟨own,run,e,shaped⟩ := finishes (contract_runs lists q mine low)
      obtain ⟨missing,run',blank⟩ := finishes Few.new
      obtain ⟨w,run'',sound⟩ := finishes (Supplied.new true)
      obtain ⟨v,ys,_,_,items,full,few,_,kids⟩ := lists.open tight
      rw [run,bind_ok,run',bind_ok,run'',bind_ok,items,bind_ok]
      unfold Paid spent at paid1
      obtain ⟨⟨v1,m2,w2,f2⟩,run,two,owes,good⟩ := finishes (arguments_loop next q.toReaches lists low
        shaped (alloc.vec.Vec.deref v) (by simpa using kids) (B := t1.omissions.val.length + left m1)
        (by omega) (alloc.vec.Vec.len t1.omissions) _ t1.omissions m1 missing w false 0#usize 0 ys
        (by simp; rfl) ⟨by simp,by simp⟩ (by simpa using blank) sound (by simpa using full) (by omega))
      rw [run,bind_ok]
      simp only [uncurry_apply_pair]
      obtain ⟨least,sum⟩ := owes
      dsimp only at two good least sum
      have grown := next.omit v1
      have size : spent {t1 with omissions := v1} + left m2 +
          (if (alloc.vec.Vec.len t1.omissions).val < v1.val.length then 1 else 0) ≤ P := by
        unfold spent
        dsimp only
        omega
      have paid2 : Paid {t1 with omissions := v1} m2 P := by
        unfold Paid
        omega
      split
      · rename_i more
        have more' : (alloc.vec.Vec.len t1.omissions).val < v1.val.length := by scalar_tac
        rw [ite_eq_left more'] at size
        simp only [lift,bind_ok]
        obtain ⟨v2,push,end_,sum2⟩ := grown.issue (f := ⟨id,.Unsupplied d
          ⟨alloc.vec.Vec.len t1.omissions,alloc.vec.Vec.len v1,core.num.Usize.saturating_sub
            (alloc.vec.Vec.len v1) (alloc.vec.Vec.len t1.omissions)⟩⟩) (by omega)
          ⟨by rw [p.under.count]; exact low,from_⟩ (fun i eq => by
            cases Result.ok_injective eq
            exact kept)
        dsimp only at push
        rw [push,bind_ok]
        exact returns rfl ⟨end_,one.trans two,by unfold Paid; dsimp only at sum2 ⊢; omega,by simp⟩
      · split
        · split
          · exact returns rfl ⟨grown,one.trans two,paid2,by simp⟩
          · refine returns rfl ⟨grown,one.trans two,paid2,?_⟩
            rintro _ ⟨⟩
            exact good
        · exact returns rfl ⟨grown,one.trans two,paid2,by simp⟩

/-! ## The call -/

theorem invoke_wide (loose : Loose Q) (p : State Q h x y m g (i+1) r c)
    (low : n.val < g.nodes.val.length) {q : graph.Rows} (args : q.val < g.rows.val.length) :
    rewrite.invoke g m n q ⦃ o z u => o.val < z.nodes.val.length ∧ State Q h x y u z i r c ∧
      Moves m g u z ∧ Swells g z 0 ⦄ := by
  obtain ⟨⟨o,z,u⟩,run,here,state,move⟩ := finishes (invoke_runs loose p low args)
  refine returns run ⟨here,state,move,.tight fun T broad fit => ?_⟩
  obtain ⟨_,again,_,last,_⟩ := finishes (invoke_runs loose (squeeze p broad fit) low args)
  cases Result.ok_injective (run.symm.trans again)
  exact broad_left last

/-- The only written row of a closed body can pass its own arguments on. -/
theorem forwards_runs (loose : Loose Q) (q : Reached h sc used) (lists : Views h g)
    (choose : Elected h s) (few : Compact h s) (p : State Q h x y m g (i+pass+1) (r+pass+1) c)
    (note : Booked K g t z) (mine : used id) (low : id.val < h.bodies.val.length)
    (here : n.val < h.nodes.val.length) (kept : K n) (room : z < Usize.max) (paid : Paid t mt P)
    (most : P ≤ 16777216) :
    katlang_kernel.rewrite.forward.Rewrites.forward t g m sc s (id,n) mt ⦃ o t' z' u m' =>
      o.val < z'.nodes.val.length ∧ Booked K z' t' (z+1) ∧ Later mt m' ∧ Paid t' m' P ∧
        State Q h x y u z' i r c ∧ Moves m g u z' ∧ Swells g z' 0 ⦄ := by
  have fit := RustM3.Driver.platform
  have here' : n.val < g.nodes.val.length := here.trans_le p.under.nodes.length_le
  have less : State Q h x y m g i r c := p.weaken (by omega) (by omega) le_rfl
  have keep : ∀ (t' : rewrite.Rewrites) (m' : budget.Meter), Booked K g t' z → Later mt m' →
      Paid t' m' P → (Result.ok (n,t',g,m,m')) ⦃ o t' z' u m' => o.val < z'.nodes.val.length ∧
        Booked K z' t' (z+1) ∧ Later mt m' ∧ Paid t' m' P ∧ State Q h x y u z' i r c ∧
          Moves m g u z' ∧ Swells g z' 0 ⦄ :=
    fun t' m' ok after cost => returns rfl ⟨here',ok.move (.refl g) (Nat.le_succ z),after,cost,less,
      .refl m g,.same rfl⟩
  have same := keep t mt note (.refl mt) paid
  unfold katlang_kernel.rewrite.forward.Rewrites.forward
  simp only [uncurry_apply_pair]
  obtain ⟨usage,run,mem⟩ := finishes (usage_runs choose here)
  rw [run,bind_ok]
  cases target : usage.callee with
  | none => exact same
  | some callee =>
    have there := choose.callees usage mem callee target
    dsimp only
    unfold signature.equations.closed
    obtain ⟨a,_,run,inside⟩ := body_at p low
    rw [run,bind_ok]
    refine via (fun _ => True) (by cases a.kind <;> exact returns rfl trivial) fun closed _ => ?_
    refine via (fun r : graph.Node × Bool => r.1 = n) ?_ ?_
    · split
      · obtain ⟨l,_,run⟩ := q.level low
        rw [run,bind_ok]
        split
        · rw [bind_ok]
          obtain ⟨o,run,_⟩ := finishes (only_known (List.getElem?_eq_getElem
            (inside.2.1 : a.output.val < g.rows.val.length)))
          rw [run,bind_ok]
          cases o with
          | none => exact returns rfl rfl
          | some row =>
            dsimp only
            refine via (fun _ => True) (by split <;> exact returns rfl trivial) fun c _ => ?_
            exact returns rfl rfl
        · exact returns rfl rfl
      · exact returns rfl rfl
    rintro ⟨n1,lone⟩ rfl
    simp only [uncurry_apply_pair]
    obtain ⟨sg,run,_⟩ := finishes (signature_runs choose there)
    rw [run,bind_ok]
    -- A family costs 2 for its problem.
    have family : ∀ why, (do
        let (b,meter1) ← budget.Meter.allocate mt 2#usize
        if b
        then
          let v ← alloc.vec.Vec.push t.issues
            (⟨id,rewrite.forward.Problem.Family n1 callee why lone⟩ : rewrite.forward.Fault)
          Result.ok (n1,{t with issues := v},g,m,meter1)
        else Result.ok (n1,t,g,m,meter1)) ⦃ o t' z' u m' => o.val < z'.nodes.val.length ∧
          Booked K z' t' (z+1) ∧ Later mt m' ∧ Paid t' m' P ∧ State Q h x y u z' i r c ∧
            Moves m g u z' ∧ Swells g z' 0 ⦄ := by
      intro why
      obtain ⟨⟨b,m1⟩,run,after,yes,_⟩ := finishes (charge mt 2#usize)
      rw [run,bind_ok]
      simp only [uncurry_apply_pair]
      split
      · rename_i good
        have cost := (yes good).2
        have : (2#usize : Usize).val = 2 := rfl
        have paid' := paid
        unfold Paid at paid'
        obtain ⟨v,push,last,sum⟩ := note.issue (f := ⟨id,.Family n1 callee why lone⟩) (by omega)
          ⟨by rw [p.under.count]; exact low,here',by rw [p.under.count]; exact there⟩ (fun i eq => by
            cases Result.ok_injective eq
            exact kept)
        rw [push,bind_ok]
        exact keep _ _ last after (by unfold Paid; omega)
      · exact keep _ _ note after (paid.later after rfl)
    cases sg with
    | Family why =>
      dsimp only
      split
      · exact family why
      · split
        · exact same
        · obtain ⟨b,run,_⟩ := finishes (value_runs (s := s) usage.role)
          rw [run,bind_ok]
          split
          · exact family why
          · exact same
    | _ =>
      dsimp only
      split
      · obtain ⟨o,run,known⟩ := finishes (contract_tight choose few there)
        rw [run,bind_ok]
        cases o with
        | none => exact same
        | some ps =>
          have tight := known ps rfl
          obtain ⟨v,_,_,run⟩ := lists.items tight.low
          obtain ⟨b,run'⟩ := empty_ends (alloc.vec.Vec.deref v)
          dsimp only
          rw [run,bind_ok,run',bind_ok]
          split
          · exact same
          · obtain ⟨⟨o,t1,m1⟩,run,next,after,paid1,good⟩ := finishes (arguments_runs
              (d := ⟨n1,callee,ps⟩) note q lists less mine low here' kept tight paid most)
            rw [run,bind_ok]
            simp only [uncurry_apply_pair]
            cases o with
            | none => exact keep _ _ next after paid1
            | some w =>
              obtain ⟨⟨args,w1,z1,u1⟩,run,row,state,move,_,wide⟩ := finishes (build_runs (i := i+1)
                (r := r) lists loose.forwarding loose.rebuilt (p.weaken (by omega) le_rfl le_rfl)
                  (good w rfl) tight)
              dsimp only
              rw [run,bind_ok]
              simp only [uncurry_apply_pair]
              obtain ⟨⟨call,z2,u2⟩,run,at_,state2,move2,wide2⟩ := finishes (invoke_wide loose state
                (move.low here') row)
              rw [run,bind_ok]
              simp only [uncurry_apply_pair]
              have both := move.trans move2
              obtain ⟨v2,push,last,eq⟩ := (next.move both.under le_rfl).apply
                (f := ⟨id,⟨n1,callee,ps⟩,call,args,true⟩) (by omega)
                ⟨by rw [state2.under.count]; exact low,both.low here',by
                  dsimp only
                  rw [both.patterns,lists.patterns]
                  exact tight.low,at_,row.trans_le move2.under.rows.length_le⟩
              rw [push,bind_ok]
              exact returns rfl ⟨at_,last,after,paid1.later (.refl m1) eq,state2,both,
                (Swells.fresh wide move.under).trans wide2 move.under move2.under⟩
      · exact same

end RustM4.Configured.SourceRenewing
