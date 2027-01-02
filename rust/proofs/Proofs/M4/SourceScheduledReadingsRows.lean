import Proofs.M4.SourceScheduledReadingsTexts

/-! The expressions of one body. Every expression that the walk takes from its
stack is paid, so the work that is left bounds the stack. -/

namespace RustM4.Configured.SourceScheduledReadings

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open SourceScheduledChecks hiding Stored
open exposure.clause (Clause Piece Part)

variable {p g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {map : overlay.Map}
  {c d : Clause} {P e r k m M : Nat} {i j : Usize} {id : graph.Instance} {n : graph.Node}

/-- How many expressions one expression writes. -/
def fan (g : graph.Graph) (j : Nat) : Nat :=
  match g.nodes.val[j]? with
  | some e => ((children g e.term).getD []).length
  | none => 0

/-- No expression writes more than the paid work can keep waiting. -/
def Broad (g : graph.Graph) : Prop :=
  ∃ F, (∀ j, fan g j ≤ F) ∧ 1 + F * 171798708224 ≤ Usize.max

/-- No list is longer than its index. -/
theorem loose (g : graph.Graph) : Narrow g Usize.max :=
  ⟨fun v _ => by scalar_tac,fun v _ => by scalar_tac,fun x _ => by scalar_tac⟩

theorem parts_of (h : Mapped p g s f map) {b : graph.Expression}
    (read : g.nodes.val[n.val]? = some b) : ∃ xs, children g b.term = some xs ∧
      xs.length = fan g n.val ∧ ∀ x ∈ xs, Stored g x.1 := by
  obtain ⟨xs,ordered,_,all⟩ := h.children_listed (loose g) (h.terms b (List.mem_of_getElem? read))
  exact ⟨xs,ordered,by simp [fan,read,ordered],all⟩

/-- The loop pushes a prefix of the children in order. A failed charge ends the walk. -/
private theorem child_steps {t : graph.Term} {xs : List Address}
    (ordered : children g t = some xs) (all : ∀ x ∈ xs, Stored g x.1) (wide : M ≤ Usize.max)
    (top : xs.length ≤ Usize.max)
    {L : Usize → Clause → walk.Pending graph.Node → Result (Clause × walk.Pending graph.Node)}
    (step : ∀ i c w, L i c w = (do
      let o ← walk.child g t i
      match o with
      | none => ok (c,w)
      | some x =>
        let (node,_) := x
        let (b,m) ← budget.Meter.spend c.paths.clock 1#usize
        if b then
          let w1 ← walk.Pending.push w node
          let i1 ← lift (core.num.Usize.saturating_add i 1#usize)
          L i1 {c with paths := {c.paths with clock := m}} w1
        else ok ({c with paths := {c.paths with clock := m}},w))) (d : Nat) :
    ∀ (i : Usize) {c : Clause} {w : walk.Pending graph.Node} {m : Nat},
      i.val + d = xs.length → Clear g P e r k c → Pile (Stored g) M m w → m + d ≤ M →
      L i c w ⦃ y z => (Clear g P e r k y ∧ Later c y) ∧
        ∃ l, l ≤ m + d ∧ Pile (Stored g) M l z ⦄ := by
  induction d with
  | zero =>
    intro i c w m eq fine pile _
    rw [step]
    obtain ⟨o,run,at_⟩ := child_order ordered i
    rw [run,bind_ok]
    rw [List.getElem?_eq_none (by omega)] at at_
    cases o with
    | none => exact returns rfl ⟨⟨fine,.refl c⟩,m,le_rfl,pile⟩
    | some x => cases at_
  | succ d ih =>
    intro i c w m eq fine pile room
    rw [step]
    obtain ⟨o,run,at_⟩ := child_order ordered i
    rw [run,bind_ok]
    have inside : i.val < xs.length := by omega
    rw [List.getElem?_eq_getElem inside] at at_
    cases o with
    | none => cases at_
    | some x =>
      obtain ⟨node,place⟩ := x
      have same : (address (node,place)).1 = node := by unfold address; cases place <;> rfl
      have ok' : Stored g node := by
        have one := all _ (List.getElem_mem inside)
        rw [← Option.some.inj at_,same] at one
        exact one
      dsimp only
      simp only [uncurry_apply_pair]
      go spends_runs c.paths.clock 1#usize as ⟨paid,clock⟩ ⟨le,_⟩
      simp only [uncurry_apply_pair]
      have moved := fine.tick (m := clock) (u := 0) le
      have on := later_tick (c := c) le
      split
      case isFalse => exact returns rfl ⟨⟨moved,on⟩,m,by omega,pile⟩
      go pile.push_runs ok' (by omega) wide as z next
      simp only [lift,bind_ok]
      obtain ⟨⟨y,z'⟩,last,⟨done,later⟩,l,size,good⟩ := finishes
        (ih (core.num.Usize.saturating_add i 1#usize) (w := z) (m := m+1) (by
          have one : (1#usize : Usize).val = 1 := rfl
          rw [RustM3.add_val _ _ (by omega)]
          omega) moved next (by omega))
      exact returns last ⟨⟨done,on.trans later⟩,l,by omega,good⟩

theorem directive_runs (h : View p g s f) (low : Stored g n) (w : graph.Name) :
    modules.directive g w n ⦃ _ => True ⦄ := by
  unfold modules.directive
  go stored_runs low as b read
  have term := h.terms b (List.mem_of_getElem? read)
  cases eq : b.term
  case Call t args =>
    rw [eq] at term
    have low : t.val < g.nodes.val.length := by
      cases term with
      | ordinary t => exact t.1
    dsimp only
    go stored_runs low as e1 _
    quick
  all_goals quick

private theorem slots_loop (wide : M ≤ Usize.max) : ∀ (xs : List graph.Node) it
    (w : walk.Pending graph.Node) (m : Nat), Rest it xs → (∀ x ∈ xs, Stored g x) →
      Pile (Stored g) M m w → m + xs.length ≤ M →
        Clause.slots_loop it w ⦃ z => Pile (Stored g) M (m + xs.length) z ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it w m rest _ pile _
    rw [Clause.slots_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl pile
  | cons x xs ih =>
    intro it w m rest all pile room
    obtain ⟨jt,get,later⟩ := more rest
    rw [List.length_cons] at room ⊢
    rw [Clause.slots_loop.eq_def,get,bind_ok,uncurry_apply_pair]
    dsimp only
    go pile.push_runs (all x List.mem_cons_self) (by omega) wide as z next
    obtain ⟨y,last,good⟩ := finishes (ih jt z (m+1) later
      (fun y hit => all y (List.mem_cons_of_mem _ hit)) next (by omega))
    refine returns last ?_
    rw [show m + (xs.length + 1) = m + 1 + xs.length by omega]
    exact good

theorem expression_runs (h : Mapped p g s f map) (sign : Signed p f) (ok : Clear g P e r (k+2) c)
    {t : exposure.clause.Text} (low : t.site.val < p.bodies.val.length) (inside : Stored g n)
    {w : walk.Pending graph.Node} (pile : Pile (Stored g) M m w) (fit : m + fan g n.val ≤ M)
    (wide : M ≤ Usize.max) :
    Clause.expression c g ⟨s,f,map⟩ t n w ⦃ d z => (Clear g P e r k d ∧ Later c d) ∧
      ∃ l, l ≤ m + fan g n.val ∧ Pile (Stored g) M l z ⦄ := by
  have idle : Clear g P e r k c := ok.weaken le_rfl (by omega)
  unfold Clause.expression
  go stored_runs inside as b read
  obtain ⟨xs,ordered,count,all⟩ := parts_of h read
  have same : m ≤ m + fan g n.val := Nat.le_add_right _ _
  have plain : ∀ {L : Usize → Clause → walk.Pending graph.Node → Result (Clause × walk.Pending graph.Node)},
      (∀ i c w, L i c w = (do
        let o ← walk.child g b.term i
        match o with
        | none => .ok (c,w)
        | some x =>
          let (node,_) := x
          let (paid,m) ← budget.Meter.spend c.paths.clock 1#usize
          if paid then
            let w1 ← walk.Pending.push w node
            let i1 ← lift (core.num.Usize.saturating_add i 1#usize)
            L i1 {c with paths := {c.paths with clock := m}} w1
          else .ok ({c with paths := {c.paths with clock := m}},w))) → (do
        let q ← graph.Graph.property g f.prelude.directive
        let o ← modules.directive g q.name n
        if core.option.Option.is_some o then do
          let c1 ← Clause.change c t.reader.value
          .ok (c1,w)
        else L 0#usize c w) ⦃ d z => (Clear g P e r k d ∧ Later c d) ∧
          ∃ l, l ≤ m + fan g n.val ∧ Pile (Stored g) M l z ⦄ := by
    intro L step
    go h.property h.directive as q _
    go directive_runs h.toView inside q.name as o _
    split
    · go changed_runs idle t.reader.value as d hit
      exact returns rfl ⟨hit,m,same,pile⟩
    · rw [← count]
      exact child_steps ordered all wide (by omega) step xs.length 0#usize (by simp) idle pile
        (by omega)
  cases eq : b.term <;> rw [eq] at plain
  case Read x =>
    dsimp only
    go reading_runs h sign ok low inside false as d hit
    exact returns rfl ⟨hit,m,same,pile⟩
  case Parameter x =>
    dsimp only
    go parameter_runs h.toView (ok.weaken (k' := k+1) le_rfl (by omega)) low x t.reader as d hit
    exact returns rfl ⟨hit,m,same,pile⟩
  case Block x => exact returns rfl ⟨⟨idle,.refl c⟩,m,same,pile⟩
  case Dot x y q o z =>
    obtain ⟨one,two,three⟩ := h.dot_low read eq
    dsimp only
    go stored_runs one as b1 _
    refine via (fun _ => True) (by quick) fun b2 _ => ?_
    have size : fan g n.val = 2 + (match o with
      | none => 0
      | some l => match g.rows.val[l.val]? with
        | none => 0
        | some v => v.val.length) := by
      rw [← count]
      rw [eq] at ordered
      cases o with
      | none =>
        simp only [children,Option.some.injEq] at ordered
        rw [← ordered]
        rfl
      | some l =>
        obtain ⟨v,row⟩ : ∃ v, g.rows.val[l.val]? = some v :=
          ⟨_,List.getElem?_eq_getElem (three l rfl)⟩
        simp only [children,row,Option.map_some,Option.some.injEq] at ordered
        rw [← ordered]
        simp [arguments,row]
        omega
    refine via (fun x : Clause × walk.Pending graph.Node => (Clear g P e r k x.1 ∧ Later c x.1) ∧
      ∃ l, l ≤ m + 1 ∧ Pile (Stored g) M l x.2) ?_ ?_
    · split
      · go reading_runs h sign ok low one true as d hit
        exact returns rfl ⟨hit,m,by omega,pile⟩
      · go pile.push_runs one (by omega) wide as v next
        exact returns rfl ⟨⟨idle,.refl c⟩,m+1,le_rfl,next⟩
    rintro ⟨d,v⟩ ⟨hit,l,le,pile⟩
    simp only [uncurry_apply_pair]
    go h.at_runs inside as q1 _
    refine via (fun _ => True) (by unfold exposure.collect.reads_fallback; quick) fun b3 _ => ?_
    refine via (fun v : walk.Pending graph.Node => ∃ l, l ≤ m + 2 ∧ Pile (Stored g) M l v) ?_ ?_
    · split
      · obtain ⟨v',push,next⟩ := finishes (pile.push_runs two (by omega) wide)
        exact returns push ⟨l+1,by omega,next⟩
      · exact returns rfl ⟨l,by omega,pile⟩
    rintro v ⟨l,le,pile⟩
    cases o with
    | none => exact returns rfl ⟨hit,l,by omega,pile⟩
    | some q2 =>
      dsimp only
      unfold Clause.slots
      go bundle_runs (three q2 rfl) as ys ⟨zs,row,list⟩
      dsimp only
      go spends_runs d.paths.clock (Slice.len ys) as ⟨paid,clock⟩ ⟨bound,_⟩
      simp only [uncurry_apply_pair]
      have done := hit.1.tick (m := clock) (u := 0) bound
      have on := hit.2.trans (later_tick (c := d) bound)
      split
      case isFalse => exact returns rfl ⟨⟨done,on⟩,l,by omega,pile⟩
      go slice_runs ys as it rest
      rw [list] at rest
      have fan_ : fan g n.val = 2 + zs.val.length := by rw [size]; simp [row]
      go slots_loop wide zs.val it v l rest (h.rows zs (List.mem_of_getElem? row)) pile (by omega)
        as z next
      exact returns rfl ⟨⟨done,on⟩,_,by omega,next⟩
  case Number a =>
    dsimp only
    exact plain (L := fun i c w => Clause.expression_loop0 i c g w a)
      fun i c w => Clause.expression_loop0.eq_def ..
  case Text a b =>
    dsimp only
    exact plain (L := fun i c w => Clause.expression_loop1 i c g w a b)
      fun i c w => Clause.expression_loop1.eq_def ..
  case Boolean a =>
    dsimp only
    exact plain (L := fun i c w => Clause.expression_loop2 i c g w a)
      fun i c w => Clause.expression_loop2.eq_def ..
  case Empty =>
    dsimp only
    exact plain (L := fun i c w => Clause.expression_loop3 i c g w)
      fun i c w => Clause.expression_loop3.eq_def ..
  case Hole =>
    dsimp only
    exact plain (L := fun i c w => Clause.expression_loop4 i c g w)
      fun i c w => Clause.expression_loop4.eq_def ..
  case Grace a b x =>
    dsimp only
    exact plain (L := fun i c w => Clause.expression_loop5 i c g w a b x)
      fun i c w => Clause.expression_loop5.eq_def ..
  case Capture a =>
    dsimp only
    exact plain (L := fun i c w => Clause.expression_loop6 i c g w a)
      fun i c w => Clause.expression_loop6.eq_def ..
  case List a =>
    dsimp only
    exact plain (L := fun i c w => Clause.expression_loop7 i c g w a)
      fun i c w => Clause.expression_loop7.eq_def ..
  case Call a b =>
    dsimp only
    exact plain (L := fun i c w => Clause.expression_loop8 i c g w a b)
      fun i c w => Clause.expression_loop8.eq_def ..
  case Select a b =>
    dsimp only
    exact plain (L := fun i c w => Clause.expression_loop9 i c g w a b)
      fun i c w => Clause.expression_loop9.eq_def ..
  case Spread a b =>
    dsimp only
    exact plain (L := fun i c w => Clause.expression_loop10 i c g w a b)
      fun i c w => Clause.expression_loop10.eq_def ..
  case Unary a b =>
    dsimp only
    exact plain (L := fun i c w => Clause.expression_loop11 i c g w a b)
      fun i c w => Clause.expression_loop11.eq_def ..
  case Binary a b x =>
    dsimp only
    exact plain (L := fun i c w => Clause.expression_loop12 i c g w a b x)
      fun i c w => Clause.expression_loop12.eq_def ..
  case Comparison a b =>
    dsimp only
    exact plain (L := fun i c w => Clause.expression_loop13 i c g w a b)
      fun i c w => Clause.expression_loop13.eq_def ..

end RustM4.Configured.SourceScheduledReadings
