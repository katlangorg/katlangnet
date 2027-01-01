import Proofs.M4.SourceScheduledRewritingForward

/-! The calls that a rewrite inserts, with the arguments of a forwarding body
or with those of a demand. -/

namespace RustM4.Configured.SourceScheduledRewriting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open SourceScheduledResolution (truly)
open Host.Storage (TermAddress)
open Patterns (Expansion Contents child Ready)

variable {b g h k g0 p : graph.Graph} {m u v m0 : overlay.Map} {n : graph.Node}
  {Q : Nat → overlay.Origin → Prop} {x y i r c j z e : Nat} {t : rewrite.Rewrites}
  {w : rewrite.Builder} {ps : graph.Patterns} {s : signature.Selection} {sc : scope.Scopes}
  {used : graph.Instance → Prop} {id : graph.Instance} {a : graph.Pattern}
  {d : signature.seal.Demand}

/-- The origins that a rewrite may give to a new expression. -/
structure Loose (Q : Nat → overlay.Origin → Prop) : Prop where
  forwarding : ∀ j l, Q j (.Forwarding l)
  rebuilt : ∀ j, Q j .Rebuilt
  spread : ∀ j l, Q j (.Spread l)
  still : ∀ i j o, Q i o → Q j o

/-- The body of an instance, read from a longer program. -/
theorem body_at (p : State Q h x y m g i r c) (low : id.val < h.bodies.val.length) :
    ∃ a, g.bodies.val[id.val]? = some a ∧ graph.Graph.body g id = .ok a ∧
      Host.Bounds.Body g g.bodies.val.length a := by
  have low' : id.val < g.bodies.val.length := by rw [p.under.count]; exact low
  have read := List.getElem?_eq_getElem low'
  exact ⟨_,read,(Admit.body_iff ..).mpr read,p.inside.bodies _ (List.getElem_mem low')⟩

theorem refused_runs (note : Noted g t z) (q : Reaches h sc used) (lists : Reads h g)
    (p : State Q h x y m g i r c) (mine : used id) (low : id.val < h.bodies.val.length)
    (from_ : d.reference.val < g.nodes.val.length) (inside : d.patterns.val < h.patterns.val.length)
    (room : z + 268435458 ≤ Usize.max) (fit : 536870914 ≤ Usize.max) (mt : budget.Meter) :
    rewrite.forward.Rewrites.refused_ordinary t g sc id d mt ⦃ _b t' _m =>
      Noted g t' (z + 268435458) ⦄ := by
  unfold rewrite.forward.Rewrites.refused_ordinary
  have keep : ∀ (f : Bool) (mt : budget.Meter), (Result.ok (f,t,mt)) ⦃ _b t' _m =>
      Noted g t' (z + 268435458) ⦄ := fun f mt => returns rfl (note.move (.refl g) (by omega))
  obtain ⟨l,read,run⟩ := q.level low
  rw [run,bind_ok]
  cases up : l.parent with
  | none => exact keep _ _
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
        · exact keep _ _
        · obtain ⟨w,_,mem,run⟩ := lists.items (q.signed id mine l read)
          have few := lists.lists.short mem
          rw [run,bind_ok]
          obtain ⟨flat,run,_⟩ := finishes (flat_loop (alloc.vec.Vec.deref w) (by simpa using few) fit _
            true 0#usize (by simp; rfl))
          rw [run,bind_ok]
          split
          · obtain ⟨o,run,_⟩ := finishes (note.ordinary.1.get parent d.patterns)
            rw [run,bind_ok]
            refine via (fun r : rewrite.Rewrites × budget.Meter => Noted g r.1 (z + 268435457)) ?_ ?_
            · split
              · obtain ⟨⟨t1,m1⟩,run,next,_⟩ := finishes (ordinary_runs note q lists above inside
                  (by omega) fit mt)
                exact returns run next
              · exact returns rfl (note.move (.refl g) (by omega))
            rintro ⟨t1,m1⟩ next
            simp only [uncurry_apply_pair]
            dsimp only at next
            have last := next.move (.refl g) (Nat.le_succ _)
            obtain ⟨o,run,known⟩ := finishes (index_runs next.ordinary.1.aligned parent d.patterns)
            rw [run,bind_ok]
            cases o with
            | none => exact returns rfl last
            | some index =>
              have aligned := next.ordinary.2 index (entry_mem (known index rfl))
              dsimp only
              unfold rewrite.forward.Ordinary.remaining
              obtain ⟨l1,run,short⟩ := finishes (Short.new Unit)
              rw [run]
              simp only [lift,bind_ok]
              obtain ⟨⟨count,m2⟩,run,_⟩ := finishes (remaining_loop (alloc.vec.Vec.deref w)
                (by simpa using few) fit (i := index.first) (i1 := index.end) aligned _ m1 l1
                (core.num.Usize.saturating_sub index.end index.first) 0#usize (by simp; rfl)
                (by simpa using short))
              rw [run,bind_ok]
              simp only [uncurry_apply_pair]
              split
              · exact returns rfl last
              · split
                · exact returns rfl last
                · obtain ⟨b4,m3,run⟩ := allocate_ends m2 2#usize
                  rw [run,bind_ok]
                  simp only [uncurry_apply_pair]
                  split
                  · obtain ⟨v,push,end_⟩ := next.issue (f := ⟨id,.Unsupplied d
                      ⟨index.first,index.end,count⟩⟩) (by omega) ⟨by
                        rw [p.under.count]; exact low,from_⟩
                    rw [push,bind_ok]
                    exact returns rfl end_
                  · exact returns rfl last
          · exact keep _ _
      · exact keep _ _
    · exact keep _ _

private theorem arguments_loop (note : Noted g t z) (q : Reaches h sc used) (lists : Reads h g)
    (low : id.val < h.bodies.val.length) {own : rewrite.forward.Contract} (mine : Shaped own e)
    (items : Slice graph.Pattern) (kids : ∀ a ∈ items.val, Kid h a)
    (few : items.val.length ≤ 268435456) (room : z + 268435456 ≤ Usize.max)
    (fit : 72057594306363392 ≤ Usize.max) (first : Usize) :
    ∀ (n : Nat) (v2 : alloc.vec.Vec rewrite.forward.Omission) (mt : budget.Meter)
      (missing : catalog.Catalog) (b1 : rewrite.Builder) (supplied : Bool) (i2 : Usize),
      i2.val + n = items.val.length → v2.val.length ≤ z + i2.val → Few missing i2.val →
      Supplied b1 (i2.val * 268435457) →
      WP.spec (rewrite.forward.Rewrites.arguments_loop t.applications t.complete t.stopped t.issues v2
        t.ordinary t.lifted t.arranged t.calls t.bundles g sc id mt own missing b1 supplied first
        items i2) fun r => r.1.val.length ≤ z + 268435456 ∧ Supplied r.2.2.1 72057594306363392 := by
  intro n
  induction n with
  | zero =>
    intro v2 mt missing b1 supplied i2 at_ size few' sound
    rw [rewrite.forward.Rewrites.arguments_loop.eq_def]
    dsimp only
    rw [ite_eq_right (by scalar_tac)]
    exact returns rfl ⟨by dsimp only; omega,sound.more (by omega)⟩
  | succ n ih =>
    intro v2 mt missing b1 supplied i2 at_ size few' sound
    rw [rewrite.forward.Rewrites.arguments_loop.eq_def]
    dsimp only
    split
    · split
      · obtain ⟨b3,m1,run⟩ := spend_ends mt 1#usize
        rw [run,bind_ok]
        simp only [uncurry_apply_pair]
        have next : (core.num.Usize.saturating_add i2 1#usize).val = i2.val + 1 := by
          rw [Structural.saturated]
          simp only [UScalar.ofNatCore_val_eq]
          omega
        refine via (fun r : alloc.vec.Vec rewrite.forward.Omission × budget.Meter ×
          catalog.Catalog × rewrite.Builder × Bool => r.1.val.length ≤ z + i2.val + 1 ∧
            Few r.2.2.1 (i2.val+1) ∧ Supplied r.2.2.2.1 (i2.val * 268435457 + 268435457)) ?_ ?_
        · have keep : ∀ (f : Bool), WP.spec (Result.ok (v2,m1,missing,b1,f)) (fun r :
              alloc.vec.Vec rewrite.forward.Omission × budget.Meter ×
                catalog.Catalog × rewrite.Builder × Bool => r.1.val.length ≤ z + i2.val + 1 ∧
                  Few r.2.2.1 (i2.val+1) ∧ Supplied r.2.2.2.1 (i2.val * 268435457 + 268435457)) :=
            fun f => returns rfl ⟨by dsimp only; omega,few'.more (Nat.le_succ _),
              sound.more (by omega)⟩
          split
          · simp only [fetch,bind_ok]
            have inside : i2.val < items.val.length := by omega
            rw [List.getElem?_eq_getElem inside]
            have kid := kids _ (List.getElem_mem inside)
            generalize items.val[i2.val] = a at kid
            dsimp only
            obtain ⟨o,run,_⟩ := finishes (verdict_runs (note.omit (v := v2) (d := z + i2.val)
              (by omega) size) q lists low kid (by omega) mine)
            rw [run,bind_ok]
            cases o with
            | Reuse src =>
              dsimp only
              refine via (fun w => Supplied w (i2.val * 268435457 + 268435457)) ?_ ?_
              · split
                · rename_i c1 _
                  obtain ⟨w,run,good⟩ := finishes (supply_runs sound (by omega) c1 src 0#usize)
                  exact returns run (good.more (by omega))
                all_goals exact returns rfl (sound.more (by omega))
              exact fun w good => returns rfl ⟨by dsimp only; omega,few'.more (Nat.le_succ _),good⟩
            | Structure =>
              dsimp only
              rw [children_is,bind_ok]
              refine via (fun w => Supplied w (i2.val * 268435457 + 268435457)) ?_ ?_
              · cases inner : child a with
                | none => exact returns rfl (sound.more (by omega))
                | some l =>
                  obtain ⟨w,run,good⟩ := finishes (group_runs (id := id) lists (kid l inner) sound
                    (by omega))
                  exact returns run (good.more (by omega))
              exact fun w good => returns rfl ⟨by dsimp only; omega,few'.more (Nat.le_succ _),good⟩
            | Omit => exact keep _
            | Missing bound =>
              dsimp only
              obtain ⟨key,run,_⟩ := finishes (describe_runs lists kid (by omega))
              rw [run,bind_ok]
              obtain ⟨⟨⟨_,b5⟩,q1⟩,run,few1⟩ := finishes (few'.intern key (by omega))
              rw [run,bind_ok]
              simp only [uncurry_apply_pair]
              refine via (fun r : alloc.vec.Vec rewrite.forward.Omission × budget.Meter ×
                catalog.Catalog => r.1.val.length ≤ z + i2.val + 1 ∧ Few r.2.2 (i2.val+1)) ?_ ?_
              · split
                · refine via (fun _ => True) (by split <;> exact returns rfl trivial) fun cost _ => ?_
                  obtain ⟨b6,m3,run⟩ := allocate_ends m1 cost
                  rw [run,bind_ok]
                  simp only [uncurry_apply_pair]
                  split
                  · obtain ⟨v1,push,eq⟩ := RustM2.push v2
                      (⟨i2,bound,none⟩ : rewrite.forward.Omission) (by omega)
                    rw [push,bind_ok]
                    exact returns rfl ⟨by dsimp only; simp [eq]; omega,few1⟩
                  · rw [bind_ok]
                    exact returns rfl ⟨by dsimp only; omega,few1⟩
                · exact returns rfl ⟨by dsimp only; omega,few1⟩
              rintro ⟨v6,m4,q2⟩ ⟨size1,few2⟩
              simp only [uncurry_apply_pair]
              exact returns rfl ⟨size1,few2,sound.more (by omega)⟩
          · exact keep _
        rintro ⟨v4,m2,q1,w1,f1⟩ ⟨size1,few1,good⟩
        simp only [uncurry_apply_pair,lift,bind_ok]
        dsimp only at size1 few1 good
        exact ih v4 m2 q1 w1 f1 _ (by rw [next]; omega) (by rw [next]; omega) (by rw [next]; exact few1)
          (by rw [next]; exact good.more (by omega))
      · exact returns rfl ⟨by dsimp only; omega,sound.more (by omega)⟩
    · exact returns rfl ⟨by dsimp only; omega,sound.more (by omega)⟩

theorem arguments_runs (note : Noted g t z) (q : Reaches h sc used) (lists : Reads h g)
    (p : State Q h x y m g i r c) (mine : used id) (low : id.val < h.bodies.val.length)
    (from_ : d.reference.val < g.nodes.val.length) (inside : d.patterns.val < h.patterns.val.length)
    (room : z + 536870916 ≤ Usize.max) (fit : 72057594306363392 ≤ Usize.max) (mt : budget.Meter) :
    rewrite.forward.Rewrites.arguments t g sc id d mt ⦃ o t' _m => Noted g t' (z + 536870916) ∧
      ∀ w, o = some w → Supplied w 72057594306363392 ⦄ := by
  unfold rewrite.forward.Rewrites.arguments
  obtain ⟨⟨f,t1,m1⟩,run,next⟩ := finishes (refused_runs note q lists p mine low from_ inside
    (by omega) (by omega) mt)
  rw [run,bind_ok]
  simp only [uncurry_apply_pair]
  have last := next.move (.refl g) (show z + 268435458 ≤ z + 536870916 by omega)
  split
  · exact returns rfl ⟨last,by simp⟩
  · split
    · exact returns rfl ⟨last,by simp⟩
    · obtain ⟨own,run,e,shaped⟩ := finishes (contract_runs lists q mine low (by omega))
      obtain ⟨missing,run',blank⟩ := finishes Few.new
      obtain ⟨w,run'',sound⟩ := finishes (Supplied.new true)
      obtain ⟨v,_,mem,items⟩ := lists.items inside
      have few := lists.lists.short mem
      rw [run,bind_ok,run',bind_ok,run'',bind_ok,items,bind_ok]
      obtain ⟨⟨v1,m2,w2,f2⟩,run,size,good⟩ := finishes (arguments_loop next q lists low shaped
        (alloc.vec.Vec.deref v) (by simpa using lists.lists.kids mem) (by simpa using few) (by omega)
        fit (alloc.vec.Vec.len t1.omissions) _ t1.omissions m1 missing w false 0#usize (by simp; rfl)
        (by simpa using next.omissions) (by simpa using blank) (by simpa using sound))
      rw [run,bind_ok]
      simp only [uncurry_apply_pair]
      dsimp only at size good
      have grown := next.omit (v := v1) (d := z + 536870915) (by omega) (by omega)
      have grown' := grown.move (.refl g) (Nat.le_succ _)
      split
      · simp only [lift,bind_ok]
        obtain ⟨v2,push,end_⟩ := grown.issue (f := ⟨id,.Unsupplied d ⟨alloc.vec.Vec.len t1.omissions,
          alloc.vec.Vec.len v1,core.num.Usize.saturating_sub (alloc.vec.Vec.len v1)
            (alloc.vec.Vec.len t1.omissions)⟩⟩) (by omega) ⟨by rw [p.under.count]; exact low,from_⟩
        dsimp only at push
        rw [push,bind_ok]
        exact returns rfl ⟨end_,by simp⟩
      · split
        · split
          · exact returns rfl ⟨grown',by simp⟩
          · refine returns rfl ⟨grown',?_⟩
            rintro _ ⟨⟩
            exact good
        · exact returns rfl ⟨grown',by simp⟩

/-! ## The call -/

theorem invoke_runs (loose : Loose Q) (p : State Q h x y m g (i+1) r c)
    (low : n.val < g.nodes.val.length) {q : graph.Rows} (args : q.val < g.rows.val.length) :
    rewrite.invoke g m n q ⦃ o z u => o.val < z.nodes.val.length ∧ State Q h x y u z i r c ∧
      Moves m g u z ⦄ := by
  unfold rewrite.invoke
  obtain ⟨e,read,run⟩ := expr_known low
  rw [run,bind_ok]
  refine via (fun t => TermAddress g g.bodies.val.length t) ?_ fun t ok => ?_
  · have old := p.inside.terms e (List.mem_of_getElem? read)
    cases kind : e.term with
    | Dot a l o k f =>
      rw [kind] at old
      cases old with
      | ordinary ok =>
        refine returns rfl (.ordinary ⟨ok.1,ok.2.1,ok.2.2.1,?_⟩)
        rintro _ ⟨⟩
        exact args
    | _ => exact returns rfl (.ordinary ⟨low,args⟩)
  · obtain ⟨⟨o,u,z⟩,run,a1,a2,a3⟩ := finishes (p.from low (fun q hit =>
      loose.still _ _ _ (p.placed.origins _ q hit)) ok)
    rw [run,bind_ok]
    simp only [uncurry_apply_pair]
    exact returns rfl ⟨a1,a2,a3⟩

theorem insert_runs (loose : Loose Q) (p : State Q h x y m g (i+1) r c) (note : Noted g t z)
    (room : z < Usize.max) (low : n.val < g.nodes.val.length) {q : graph.Rows}
    (args : q.val < g.rows.val.length) (own : id.val < h.bodies.val.length)
    (from_ : d.reference.val < g.nodes.val.length) (list : d.patterns.val < g.patterns.val.length) :
    rewrite.Rewrites.insert_call t g m id d n q ⦃ o t' z' u => o.val < z'.nodes.val.length ∧
      Noted z' t' (z+1) ∧ State Q h x y u z' i r c ∧ Moves m g u z' ⦄ := by
  unfold rewrite.Rewrites.insert_call
  obtain ⟨⟨o,z',u⟩,run,here,state,move⟩ := finishes (invoke_runs loose p low args)
  rw [run,bind_ok]
  simp only [uncurry_apply_pair]
  obtain ⟨v,push,last⟩ := (note.move move.under le_rfl).apply (f := ⟨id,d,o,q,false⟩) room
    ⟨by rw [state.under.count]; exact own,move.low from_,by
      dsimp only
      rw [move.patterns]
      exact list,here,args.trans_le move.under.rows.length_le⟩
  rw [push,bind_ok]
  exact returns rfl ⟨here,last,state,move⟩

theorem signature_runs (choose : Elected h s) (low : id.val < h.bodies.val.length) :
    signature.System.signature s.system id ⦃ o => o ∈ s.system.signatures.val ⦄ := by
  unfold signature.System.signature
  have read := List.getElem?_eq_getElem (choose.signatures ▸ low :
    id.val < s.system.signatures.val.length)
  simp only [fetch,deref_val,read,bind_ok]
  exact returns rfl (List.getElem_mem _)

theorem contract_ends (choose : Elected h s) (low : id.val < h.bodies.val.length) :
    signature.seal.Selection.contract s id ⦃ o => ∀ ps, o = some ps →
      ps.val < h.patterns.val.length ⦄ := by
  unfold signature.seal.Selection.contract
  obtain ⟨o,run,mem⟩ := finishes (signature_runs choose low)
  rw [run,bind_ok]
  cases o with
  | Family _ => exact returns rfl (by simp)
  | Absent => exact returns rfl (by simp)
  | Known l =>
    cases l with
    | External ps =>
      refine returns rfl ?_
      rintro _ ⟨⟩
      exact choose.external _ mem
    | Equation k =>
      obtain ⟨o,run,known⟩ := finishes (answer_runs (s := s) k)
      dsimp only
      rw [run,bind_ok]
      cases o with
      | none => exact returns rfl (by simp)
      | some a =>
        refine returns rfl ?_
        rintro _ ⟨⟩
        exact choose.answers a (known a rfl)

/-- The only written row of a closed body can pass its own arguments on. -/
theorem forward_runs (loose : Loose Q) (q : Reaches h sc used) (lists : Reads h g)
    (choose : Elected h s) (p : State Q h x y m g (i+walk+1) (r+walk+1) c) (note : Noted g t z)
    (mine : used id) (low : id.val < h.bodies.val.length) (here : n.val < h.nodes.val.length)
    (room : z + 536870918 ≤ Usize.max) (fit : 72057594306363392 ≤ Usize.max) (mt : budget.Meter) :
    rewrite.forward.Rewrites.forward t g m sc s (id,n) mt ⦃ o t' z' u _m =>
      o.val < z'.nodes.val.length ∧ Noted z' t' (z + 536870918) ∧ State Q h x y u z' i r c ∧
        Moves m g u z' ⦄ := by
  have here' : n.val < g.nodes.val.length := here.trans_le p.under.nodes.length_le
  have less : State Q h x y m g i r c := p.weaken (by omega) (by omega) le_rfl
  have keep : ∀ (t' : rewrite.Rewrites) (mt : budget.Meter), Noted g t' (z + 536870918) →
      (Result.ok (n,t',g,m,mt)) ⦃ o t' z' u _m => o.val < z'.nodes.val.length ∧
        Noted z' t' (z + 536870918) ∧ State Q h x y u z' i r c ∧ Moves m g u z' ⦄ :=
    fun t' mt ok => returns rfl ⟨here',ok,less,.refl m g⟩
  have same := note.move (.refl g) (show z ≤ z + 536870918 by omega)
  unfold rewrite.forward.Rewrites.forward
  simp only [uncurry_apply_pair]
  obtain ⟨usage,run,mem⟩ := finishes (usage_runs choose here)
  rw [run,bind_ok]
  cases target : usage.callee with
  | none => exact keep _ _ same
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
    have fault : ∀ why, Faulted g ⟨id,.Family n1 callee why lone⟩ := fun why =>
      ⟨by rw [p.under.count]; exact low,here',by rw [p.under.count]; exact there⟩
    cases sg with
    | Family why =>
      dsimp only
      split
      · obtain ⟨b,m1,run⟩ := allocate_ends mt 2#usize
        rw [run,bind_ok]
        simp only [uncurry_apply_pair]
        split
        · obtain ⟨v,push,last⟩ := note.issue (by omega) (fault why)
          rw [push,bind_ok]
          exact keep _ _ (last.move (.refl g) (by omega))
        · exact keep _ _ same
      · split
        · exact keep _ _ same
        · obtain ⟨b,run,_⟩ := finishes (value_runs (s := s) usage.role)
          rw [run,bind_ok]
          split
          · obtain ⟨b,m1,run⟩ := allocate_ends mt 2#usize
            rw [run,bind_ok]
            simp only [uncurry_apply_pair]
            split
            · obtain ⟨v,push,last⟩ := note.issue (by omega) (fault why)
              rw [push,bind_ok]
              exact keep _ _ (last.move (.refl g) (by omega))
            · exact keep _ _ same
          · exact keep _ _ same
    | _ =>
      dsimp only
      split
      · obtain ⟨o,run,known⟩ := finishes (contract_ends choose there)
        rw [run,bind_ok]
        cases o with
        | none => exact keep _ _ same
        | some ps =>
          have list := known ps rfl
          obtain ⟨v,_,_,run⟩ := lists.items list
          obtain ⟨b,run'⟩ := empty_ends (alloc.vec.Vec.deref v)
          dsimp only
          rw [run,bind_ok,run',bind_ok]
          split
          · exact keep _ _ same
          · obtain ⟨⟨o,t1,m1⟩,run,next,good⟩ := finishes (arguments_runs (d := ⟨n1,callee,ps⟩) note q
              lists less mine low here' list (by omega) fit mt)
            rw [run,bind_ok]
            simp only [uncurry_apply_pair]
            cases o with
            | none => exact keep _ _ (next.move (.refl g) (by omega))
            | some w =>
              obtain ⟨⟨args,w1,z1,u1⟩,run,row,state,move⟩ := finishes (build_runs (i := i+1) (r := r)
                lists loose.forwarding loose.rebuilt (p.weaken (by omega) le_rfl le_rfl) (good w rfl)
                  list)
              dsimp only
              rw [run,bind_ok]
              simp only [uncurry_apply_pair]
              obtain ⟨⟨call,z2,u2⟩,run,at_,state2,move2⟩ := finishes (invoke_runs loose state
                (move.low here') row)
              rw [run,bind_ok]
              simp only [uncurry_apply_pair]
              have both := move.trans move2
              obtain ⟨v2,push,last⟩ := (next.move both.under le_rfl).apply
                (f := ⟨id,⟨n1,callee,ps⟩,call,args,true⟩) (by omega)
                ⟨by rw [state2.under.count]; exact low,both.low here',by
                  dsimp only
                  rw [both.patterns,lists.patterns]
                  exact list,at_,row.trans_le move2.under.rows.length_le⟩
              rw [push,bind_ok]
              exact returns rfl ⟨at_,last.move (.refl _) (by omega),state2,both⟩
      · exact keep _ _ same

theorem Noted.table (a : Noted p t z) (key : catalog.Key) :
    catalog.Table.get t.arranged key ⦃ o => ∀ q, o = some q → q.val < p.rows.val.length ⦄ := by
  unfold catalog.Table.get
  obtain ⟨o,run,_⟩ := finishes (a.arranged.1.find key)
  rw [run,bind_ok]
  cases o with
  | none => exact returns rfl (by simp)
  | some i =>
    simp only [fetch,deref_val]
    refine returns rfl ?_
    intro q hit
    exact a.arranged.2.2 q (List.mem_of_getElem? hit)

/-- The arguments of a demand come from the bindings around the owner. -/
theorem demanded_runs (loose : Loose Q) (q : Reaches h sc used) (lists : Reads h g)
    (choose : Elected h s) (p : State Q h x y m g (i+walk+walk) (r+walk+walk+1+walk+1) c)
    (note : Noted g t z) (titled : Titled m g) (low : id.val < h.bodies.val.length)
    (here : n.val < h.nodes.val.length) (room : z + 4 ≤ Usize.max)
    (fit : 72057594306363392 ≤ Usize.max) (mt : budget.Meter) :
    rewrite.Rewrites.demanded t g m sc s (id,n) mt ⦃ o t' z' u _m => Noted z' t' (z + 4) ∧
      State Q h x y u z' i r c ∧ Moves m g u z' ∧ ∀ d a, o = some (d,a) →
        a.val < z'.rows.val.length ∧ d.reference.val < z'.nodes.val.length ∧
          d.patterns.val < z'.patterns.val.length ⦄ := by
  have less : State Q h x y m g i r c := p.weaken (by omega) (by omega) le_rfl
  have keep : ∀ (mt : budget.Meter), (Result.ok ((none : Option (signature.seal.Demand × graph.Rows)),
      t,g,m,mt)) ⦃ o t' z' u _m => Noted z' t' (z + 4) ∧
        State Q h x y u z' i r c ∧ Moves m g u z' ∧ ∀ d a, o = some (d,a) →
          a.val < z'.rows.val.length ∧ d.reference.val < z'.nodes.val.length ∧
            d.patterns.val < z'.patterns.val.length ⦄ :=
    fun mt => returns rfl ⟨note.move (.refl g) (by omega),less,.refl m g,by simp⟩
  unfold rewrite.Rewrites.demanded
  simp only [uncurry_apply_pair]
  obtain ⟨usage,run,mem⟩ := finishes (usage_runs choose here)
  rw [run,bind_ok]
  cases want : usage.demand with
  | none => exact keep mt
  | some d =>
    obtain ⟨one,two,three⟩ := choose.demands usage mem d want
    have one' : d.reference.val < g.nodes.val.length := one.trans_le p.under.nodes.length_le
    have three' : d.patterns.val < g.patterns.val.length := by rw [lists.patterns]; exact three
    dsimp only
    split
    · exact keep mt
    · obtain ⟨key,run,size,_⟩ := Ownership.pair id d.patterns
      rw [run,bind_ok]
      obtain ⟨b,run,_⟩ := finishes (uniform_runs choose two)
      rw [run,bind_ok]
      refine via (fun _ => True) ?_ fun key1 _ => ?_
      · split
        · exact returns rfl trivial
        · exact truly (titled.view_key d.reference key (by simp [size]; omega))
      obtain ⟨b1,m1,run⟩ := spend_ends mt (alloc.vec.Vec.len key1.symbols)
      rw [run,bind_ok]
      simp only [uncurry_apply_pair]
      split
      · obtain ⟨o,run,known⟩ := finishes (note.table key1)
        rw [run,bind_ok]
        cases o with
        | some rows =>
          refine returns rfl ⟨note.move (.refl g) (by omega),less,.refl m g,?_⟩
          rintro _ _ ⟨⟩
          exact ⟨known rows rfl,one',three'⟩
        | none =>
          dsimp only
          obtain ⟨⟨o,m2⟩,run,good⟩ := finishes (sources_runs note q lists low three m1 (by omega))
          rw [run,bind_ok]
          simp only [uncurry_apply_pair]
          cases o with
          | none => exact keep m2
          | some w =>
            obtain ⟨⟨rows,t1,z1,u1⟩,run,next,row,state,move⟩ := finishes (shared_runs lists choose
              loose.forwarding loose.rebuilt p (good w rfl) (by omega) note (by omega) titled low two
                three)
            dsimp only
            rw [run,bind_ok]
            simp only [uncurry_apply_pair]
            obtain ⟨l,run,last⟩ := next.arrange (by omega) key1 row
            rw [run,bind_ok]
            refine returns rfl ⟨last.move (.refl _) (by omega),state,move,?_⟩
            rintro _ _ ⟨⟩
            exact ⟨row,move.low one',three'.trans_le move.under.patterns.length_le⟩
      · exact keep m1

end RustM4.Configured.SourceScheduledRewriting
