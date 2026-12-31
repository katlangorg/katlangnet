import Proofs.M4.SourceScheduledRewritingGrow

/-! Copy one expression with the current forms of its parts. A changed row or
chain is stored again, an unchanged one is shared. -/

namespace RustM4.Configured.SourceScheduledRewriting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open Host.Storage (TermAddress)

variable {b g h k : graph.Graph} {m u v : overlay.Map} {n : graph.Node}
  {Q : Nat → overlay.Origin → Prop} {x y i r c j : Nat}

private theorem bundle_loop (p : State Q b x y m g i r c) :
    ∀ (xs : List graph.Node) (it : core.slice.iter.Iter graph.Node) (changed : Bool)
      (list : alloc.vec.Vec graph.Node), Rest it xs → (∀ j ∈ xs, j.val < g.nodes.val.length) →
      (∀ j ∈ list.val, j.val < g.nodes.val.length) → list.val.length + xs.length ≤ Usize.max →
      overlay.Map.bundle_loop it m changed list
        ⦃ _b w => (∀ j ∈ w.val, j.val < g.nodes.val.length) ∧
          w.val.length = list.val.length + xs.length ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it changed list pending _ all _
    rw [overlay.Map.bundle_loop.eq_def,exhausted pending,bind_ok]
    exact returns rfl ⟨all,rfl⟩
  | cons z zs ih =>
    intro it changed list pending low all room
    obtain ⟨next,get,later⟩ := RustM2.more pending
    rw [overlay.Map.bundle_loop.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    rw [List.length_cons] at room
    refine via _ (p.output (low z List.mem_cons_self)) (fun o ok => ?_)
    refine via (fun _ => True) (by split <;> exact returns rfl trivial) (fun d _ => ?_)
    obtain ⟨w,push,eq⟩ := RustM2.push list o (by omega)
    rw [push,bind_ok]
    obtain ⟨⟨e,l⟩,run,good,size⟩ := finishes (ih next d w later
      (fun j hit => low j (List.mem_cons_of_mem _ hit)) (by
        intro j hit
        rw [eq,List.mem_append,List.mem_singleton] at hit
        rcases hit with hit | rfl
        · exact all j hit
        · exact ok) (by simp [eq]; omega))
    refine returns run ⟨good,?_⟩
    simp only [size,eq,List.length_append,List.length_cons,List.length_nil]
    omega

/-- The row with the current forms of its entries. -/
theorem State.bundle (p : State Q b x y m g i (r+1) c) {q : graph.Rows}
    (low : q.val < g.rows.val.length) :
    overlay.Map.bundle m g q ⦃ o z => o.val < z.rows.val.length ∧ State Q b x y m z i r c ∧
      Moves m g m z ∧ z.nodes = g.nodes ⦄ := by
  have read := List.getElem?_eq_getElem low
  generalize g.rows.val[q.val] = row at read
  have inside := p.inside.rows row (List.mem_of_getElem? read)
  unfold overlay.Map.bundle graph.Graph.bundle_items
  simp only [fetch,deref_val,read,bind_ok]
  refine via (fun it => Rest it row.val) (iter_runs row) (fun it pending => ?_)
  have wide := p.left.wide row (List.mem_of_getElem? read)
  obtain ⟨⟨changed,list⟩,run,all,size⟩ := finishes (bundle_loop p row.val it false
    (alloc.vec.Vec.new _) pending inside (by simp) (by simp))
  have size : list.val.length = row.val.length := by simpa using size
  rw [run,bind_ok]
  simp only [uncurry_apply_pair]
  split
  · obtain ⟨⟨o,z⟩,run,one,two,three,four,_⟩ := finishes (p.row all (by omega))
    exact returns run ⟨one,two,three,four⟩
  · exact returns rfl ⟨low,p.weaken le_rfl (Nat.le_succ r) le_rfl,.refl m g,rfl⟩

private theorem comparison_loop (p : State Q b x y m g i r c) :
    ∀ (xs : List graph.Link) (it : core.slice.iter.Iter graph.Link) (changed : Bool)
      (list : alloc.vec.Vec graph.Link), Rest it xs →
      (∀ j ∈ xs, j.operand.val < g.nodes.val.length) →
      (∀ j ∈ list.val, j.operand.val < g.nodes.val.length) →
      list.val.length + xs.length ≤ Usize.max →
      overlay.Map.comparison_loop it m changed list
        ⦃ _b w => (∀ j ∈ w.val, j.operand.val < g.nodes.val.length) ∧
          w.val.length = list.val.length + xs.length ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it changed list pending _ all _
    rw [overlay.Map.comparison_loop.eq_def,exhausted pending,bind_ok]
    exact returns rfl ⟨all,rfl⟩
  | cons z zs ih =>
    intro it changed list pending low all room
    obtain ⟨next,get,later⟩ := RustM2.more pending
    rw [overlay.Map.comparison_loop.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    rw [List.length_cons] at room
    refine via _ (p.output (low z List.mem_cons_self)) (fun o ok => ?_)
    refine via (fun _ => True) (by split <;> exact returns rfl trivial) (fun d _ => ?_)
    obtain ⟨w,push,eq⟩ := RustM2.push list {z with operand := o} (by omega)
    rw [push,bind_ok]
    obtain ⟨⟨e,l⟩,run,good,size⟩ := finishes (ih next d w later
      (fun j hit => low j (List.mem_cons_of_mem _ hit)) (by
        intro j hit
        rw [eq,List.mem_append,List.mem_singleton] at hit
        rcases hit with hit | rfl
        · exact all j hit
        · exact ok) (by simp [eq]; omega))
    refine returns run ⟨good,?_⟩
    simp only [size,eq,List.length_append,List.length_cons,List.length_nil]
    omega

/-- The chain with the current forms of its operands. -/
theorem State.comparison (p : State Q b x y m g i r (c+1)) {q : graph.Chain}
    (low : q.val < g.links.val.length) :
    overlay.Map.comparison m g q ⦃ o z => o.val < z.links.val.length ∧ State Q b x y m z i r c ∧
      Moves m g m z ∧ z.nodes = g.nodes ⦄ := by
  have read := List.getElem?_eq_getElem low
  generalize g.links.val[q.val] = row at read
  have mem := List.mem_of_getElem? read
  unfold overlay.Map.comparison
  simp only [fetch,deref_val,read,bind_ok]
  refine via (fun it => Rest it row.val) (iter_runs row) (fun it pending => ?_)
  obtain ⟨⟨changed,list⟩,run,all,size⟩ := finishes (comparison_loop p row.val it false
    (alloc.vec.Vec.new _) pending (p.inside.operands row mem) (by simp) (by simp))
  rw [run,bind_ok]
  simp only [uncurry_apply_pair]
  have short := p.inside.chains row mem
  split
  · obtain ⟨ls,push,links,two,three⟩ := p.chain all (by simp at size; omega)
    rw [push,bind_ok]
    refine returns rfl ⟨?_,two,three,rfl⟩
    simp [links]
  · exact returns rfl ⟨low,p.weaken le_rfl le_rfl (Nat.le_succ c),.refl m g,rfl⟩

/-- The new forms of the parts of one expression. -/
theorem State.children (p : State Q b x y m g (i+1) (r+1) (c+1)) (low : n.val < g.nodes.val.length)
    (origin : ∀ p, m.places.val[n.val]? = some p → Q g.nodes.val.length p.origin) :
    overlay.Map.children m g n ⦃ o u z => o.val < z.nodes.val.length ∧ State Q b x y u z i r c ∧
      Moves m g u z ⦄ := by
  obtain ⟨e,read,run⟩ := expr_known low
  have term := p.inside.terms e (List.mem_of_getElem? read)
  have idle := p.weaken (Nat.le_succ i) (Nat.le_succ r) (Nat.le_succ c)
  -- a changed row, then the copy
  have rowed : ∀ (q : graph.Rows) (t : graph.Rows → graph.Term), q.val < g.rows.val.length →
      (∀ z o, Under g z → o.val < z.rows.val.length → TermAddress z z.bodies.val.length (t o)) →
      (do
        let (o,z) ← overlay.Map.bundle m g q
        overlay.Map.from m z n (t o)) ⦃ o u z => o.val < z.nodes.val.length ∧
          State Q b x y u z i r c ∧ Moves m g u z ⦄ := by
    intro q t inside ok
    obtain ⟨⟨o,z⟩,run,one,two,three,four⟩ := finishes (p.bundle inside)
    rw [run,bind_ok]
    simp only [uncurry_apply_pair]
    obtain ⟨⟨o',u,w⟩,run,five,six,seven⟩ := finishes (two.from (n := n) (by rw [four]; exact low)
      (by rw [four]; exact origin) (ok z o three.under one))
    exact returns run ⟨five,six.weaken le_rfl le_rfl (Nat.le_succ c),three.trans seven⟩
  have plain : ∀ t, TermAddress g g.bodies.val.length t →
      overlay.Map.from m g n t ⦃ o u z => o.val < z.nodes.val.length ∧
        State Q b x y u z i r c ∧ Moves m g u z ⦄ := by
    intro t ok
    obtain ⟨⟨o',u,w⟩,run,five,six,seven⟩ := finishes (p.from low origin ok)
    exact returns run ⟨five,six.weaken le_rfl (Nat.le_succ r) (Nat.le_succ c),seven⟩
  unfold overlay.Map.children
  rw [run,bind_ok]
  cases form : e.term <;> rw [form] at term <;> dsimp only <;>
    try exact returns rfl ⟨low,idle,.refl m g⟩
  case Grace inner l q =>
    have inside : inner.val < g.nodes.val.length := by
      cases term with
      | grace ok => exact ok
      | ordinary ok => exact ok.elim
    refine via _ (p.output inside) (fun o ok => ?_)
    exact returns rfl ⟨ok,idle,.refl m g⟩
  all_goals
    cases term
    rename_i term
  case Capture q => exact rowed q .Capture term fun z o _ ok => .ordinary ok
  case List q => exact rowed q .List term fun z o _ ok => .ordinary ok
  case Call f q =>
    refine via _ (p.output term.1) (fun w ok => ?_)
    exact rowed q (.Call w) term.2 fun z o move inside =>
      .ordinary ⟨ok.trans_le move.nodes.length_le,inside⟩
  case Select f q =>
    refine via _ (p.output term.1) (fun w ok => ?_)
    exact rowed q (.Select w) term.2 fun z o move inside =>
      .ordinary ⟨ok.trans_le move.nodes.length_le,inside⟩
  case Spread f site =>
    refine via _ (p.output term) (fun w ok => ?_)
    exact plain _ (.ordinary ok)
  case Unary op f =>
    refine via _ (p.output term) (fun w ok => ?_)
    exact plain _ (.ordinary ok)
  case Binary op f q =>
    refine via _ (p.output term.1) (fun w ok => ?_)
    refine via _ (p.output term.2) (fun w' ok' => ?_)
    exact plain _ (.ordinary ⟨ok,ok'⟩)
  case Comparison f q =>
    refine via _ (p.output term.1) (fun w ok => ?_)
    obtain ⟨⟨o,z⟩,run,one,two,three,four⟩ := finishes (p.comparison term.2)
    rw [run,bind_ok]
    simp only [uncurry_apply_pair]
    obtain ⟨⟨o',u,w⟩,run,five,six,seven⟩ := finishes (two.from (n := n) (by rw [four]; exact low)
      (by rw [four]; exact origin) (t := .Comparison w o) (.ordinary ⟨three.low ok,one⟩))
    exact returns run ⟨five,six.weaken le_rfl (Nat.le_succ r) le_rfl,three.trans seven⟩
  case Dot f key site args fall =>
    obtain ⟨one,two,three,four⟩ := term
    have finish : ∀ (z : graph.Graph) (o : Option graph.Rows), State Q b x y m z (i+1) r (c+1) →
        Moves m g m z → z.nodes = g.nodes → (∀ q ∈ o, q.val < z.rows.val.length) → (do
          let n1 ← overlay.Map.output m f
          let n2 ← overlay.Map.output m fall
          overlay.Map.from m z n (.Dot n1 key site o n2)) ⦃ o u z => o.val < z.nodes.val.length ∧
            State Q b x y u z i r c ∧ Moves m g u z ⦄ := by
      intro z o now move nodes inside
      refine via _ (p.output one) (fun w ok => ?_)
      refine via _ (p.output three) (fun w' ok' => ?_)
      obtain ⟨⟨o',u,w⟩,run,five,six,seven⟩ := finishes (now.from (n := n) (by rw [nodes]; exact low)
        (by rw [nodes]; exact origin) (t := .Dot w key site o w') (.ordinary ⟨move.low ok,
          by rw [move.under.stable.names]; exact two,move.low ok',inside⟩))
      exact returns run ⟨five,six.weaken le_rfl le_rfl (Nat.le_succ c),move.trans seven⟩
    cases args with
    | none =>
      rw [bind_ok]
      simp only [uncurry_apply_pair]
      exact finish g none (p.weaken le_rfl (Nat.le_succ r) le_rfl) (.refl m g) rfl (by simp)
    | some q =>
      obtain ⟨⟨o,z⟩,run,five,six,seven,eight⟩ := finishes (p.bundle (four q rfl))
      dsimp only
      rw [run]
      simp only [bind_ok,uncurry_apply_pair]
      exact finish z (some o) six seven eight (by simpa using five)

end RustM4.Configured.SourceScheduledRewriting
