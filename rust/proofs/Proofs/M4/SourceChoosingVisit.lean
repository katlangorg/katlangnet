import Proofs.M4.SourceChoosingLifting

/-! One visit of the role walk. It records the use and adds the steps below
the expression. -/

namespace RustM4.Configured.SourceChoosing

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement

variable {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {t : overlay.Map}
  {r : signature.roles.References} {R : graph.Node → Prop} {c : signature.Selection}

/-- Leave the path, or go on with its receiver. -/
local macro "descends " h:ident : tactic => `(tactic|
  (split <;> first
    | exact returns rfl trivial
    | (split <;> first
        | exact returns rfl trivial
        | (flag; split <;> first | exact returns rfl trivial | exact $h _ _ _ _ ‹_›))))

private theorem guard_loop (w : World g s f t R) {y : signature.System} (fit : Fit g y) {k : Nat}
    {n : graph.Node} (tree : Tree g t R k n) :
    signature.roles.link_guard_loop n g y f t ⦃ _o => True ⦄ := by
  induction tree with
  | @intro n e es _ k kept read parts _ below size ih =>
    have get : graph.Graph.expr g n = .ok e := (Admit.expr_iff ..).mpr read
    have sub : ∀ m a b l, e.term = .Dot m a b none l →
        signature.roles.link_guard_loop m g y f t ⦃ _o => True ⦄ := by
      intro m a b l eq
      rw [eq] at parts
      simp only [children,Option.some.injEq] at parts
      subst parts
      exact ih (tagged .Receiver m) (by simp)
    rw [signature.roles.link_guard_loop.eq_def]
    step with source_runs kept as ⟨o,source⟩
    split
    · exact returns rfl trivial
    rename_i raw
    step with reference_raw w (source raw rfl) as ⟨x,_,_,_,_,known⟩
    simp only [get,bind_ok]
    split
    case h_3 =>
      split
      · descends sub
      · step with key_fit fit (known _ ‹_›) as ⟨o,stored⟩
        split
        · descends sub
        · rename_i e'
          step with equation_fit fit (stored e' rfl) as ⟨q⟩
          split
          · exact returns rfl trivial
          · descends sub
    all_goals descends sub

theorem guard_runs (w : World g s f t R) {y : signature.System} (fit : Fit g y) {k : Nat}
    {n : graph.Node} (tree : Tree g t R k n) :
    signature.roles.link_guard g y f t n ⦃ _o => True ⦄ := guard_loop w fit tree

attribute [scoped step] guard_runs

theorem edge_runs (w : World g r.scopes r.facts r.map R) (q : Lists g) (h : Good g c)
    {n m : graph.Node} (kept : Kept g r.map R n) {k : Nat} (tree : Tree g r.map R k m)
    {l : graph.Node} (fallback : Kept g r.map R l) {args : Option graph.Rows}
    (stored : ∀ i, args = some i → i.val < g.rows.val.length)
    (room : c.gates.entries.val.length < Usize.max) (u : budget.Meter) :
    signature.roles.Selection.edge c g r n m (l,args) u ⦃ _e d v => Good g d ∧ Kin c d ∧ Later u v ∧
      d.gates.entries.val.length ≤ c.gates.entries.val.length + 1 ⦄ := by
  have fit := h.system
  have here := kept.1
  have below := tree.kept
  have same := Kin.refl c
  have later := Later.refl u
  unfold signature.roles.Selection.edge
  simp only [uncurry_apply_pair]
  step with route_ref w kept as ⟨route,_⟩
  refine via (fun p => p.1 = route) ?_ ?_
  · split <;> first
      | exact returns rfl rfl
      | (flag; exact returns rfl rfl)
  rintro ⟨x,unsure⟩ rfl
  simp only [uncurry_apply_pair]
  refine via (fun p => p.1 = c) ?_ ?_
  · step*
  rintro ⟨d,guard⟩ rfl
  simp only [uncurry_apply_pair]
  step*

attribute [scoped step] edge_runs

/-- What is left of a walk, with a bound on its steps and its questions. -/
inductive Todo (g : graph.Graph) (t : overlay.Map) (R : graph.Node → Prop) :
    Nat → List signature.roles.Step → Prop
  | nil : Todo g t R 0 []
  | visit {n : graph.Node} {role : signature.Role} {a q b : Nat} {rest : List signature.roles.Step}
      (tree : Tree g t R a n) (cost : q + 1 = 4 * a) (more : Todo g t R b rest) :
      Todo g t R (q+b) (.Visit n role::rest)
  | children {n : graph.Node} {e : graph.Expression} {es : List Address} {i : Usize} {a b : Nat}
      {rest : List signature.roles.Step} (read : g.nodes.val[n.val]? = some e)
      (parts : children g e.term = some es) (small : es.length ≤ Usize.max)
      (trees : Trees g t R a ((es.map Prod.fst).drop i.val)) (more : Todo g t R b rest) : Todo g t R (1+4*a+b) (.Children n i::rest)
  | slot {l : graph.Rows} {v : alloc.vec.Vec graph.Node} {i : Usize} {x : signature.roles.Argument}
      {a b : Nat} {rest : List signature.roles.Step} (read : g.rows.val[l.val]? = some v)
      (trees : Trees g t R a (v.val.drop i.val)) (more : Todo g t R b rest) :
      Todo g t R (1+4*a+b) (.Slot l i x::rest)

theorem Todo.length {b : Nat} {xs : List signature.roles.Step} (h : Todo g t R b xs) : xs.length ≤ b := by
  induction h with
  | nil => simp
  | visit tree cost _ ih => have := tree.pos; simp; omega
  | children _ _ _ _ _ ih => simp; omega
  | slot _ _ _ ih => simp; omega

theorem stacked {α : Type} {x : walk.Pending α} {xs : List α} (stack : RustM4.Stack x xs)
    (room : xs.length < Usize.max) (y : α) : walk.Pending.push x y ⦃ z => RustM4.Stack z (y::xs) ⦄ := by
  obtain ⟨z,run,ok⟩ := RustM4.Stack.push stack y room
  exact returns run ok

theorem visit_runs (w : World g r.scopes r.facts r.map R) (q : Lists g) (h : Good g c)
    {n : graph.Node} {k b : Nat} (tree : Tree g r.map R k n) {xs : List signature.roles.Step}
    (todo : Todo g r.map R b xs) {x : walk.Pending signature.roles.Step} (stack : RustM4.Stack x xs)
    (room : c.gates.entries.val.length + 4 * k + b ≤ Usize.max) (role : signature.Role) (m : budget.Meter) :
    signature.roles.Selection.visit c g r n role x m ⦃ d z v => Good g d ∧ Kin c d ∧ Later m v ∧
      ∃ ys j, Todo g r.map R j ys ∧ RustM4.Stack z ys ∧ j + 2 ≤ 4 * k + b ∧
        d.gates.entries.val.length + j + 2 ≤ c.gates.entries.val.length + 4 * k + b ⦄ := by
  obtain ⟨e,es,p,read,parts,trees,size⟩ := tree.parts
  have kept := tree.kept
  have few := todo.length
  have get : graph.Graph.expr g n = .ok e := (Admit.expr_iff ..).mpr read
  unfold signature.roles.Selection.visit
  rw [get,bind_ok]
  step with bare_ref as ⟨plain⟩
  refine via (fun p => Good g p.1 ∧ Kin c p.1 ∧ Later m p.2.2.1 ∧
    p.1.gates.entries.val.length ≤ c.gates.entries.val.length + 1) ?_ ?_
  · have free : c.gates.entries.val.length < Usize.max := by omega
    split
    · flag
      split
      · simp only [bind_ok,uncurry_apply_pair]
        exact returns (x := (c,role,m,false)) rfl ⟨h,.refl c,.refl m,by simp⟩
      · step with blocks_runs w q h kept free m as ⟨u,good,kin,later,more⟩
        obtain ⟨u,d,v⟩ := u
        simp only [bind_ok,uncurry_apply_pair]
        exact returns (x := (d,role,v,u)) rfl ⟨good,kin,later,more⟩
    · exact returns (x := (c,role,m,false)) rfl ⟨h,.refl c,.refl m,by simp⟩
  rintro ⟨c1,slot,m1,blocked⟩ ⟨good,kin,later,asked⟩
  simp only [uncurry_apply_pair]
  dsimp only at good kin later asked
  have fit := good.system
  step with at_fit fit kept.1 as ⟨here,back,low,change⟩
  step with marker_of_ref w kept as ⟨marker⟩
  refine via (fun o => ∀ i, o = some i → i.val < g.bodies.val.length) ?_ ?_
  · split
    · exact callable_ref w kept
    · exact returns rfl low
  intro callee stored
  have record : ∀ u : signature.Use, u.callee = callee →
      Good g {c1 with system := back u} ∧ Kin c {c1 with system := back u} := by
    intro u eq
    obtain ⟨fits,same⟩ := change u (eq ▸ stored)
    exact ⟨⟨fits,good.answers,good.gates⟩,
      kin.trans (congrArg (fun y => ({c1 with system := y} : signature.Selection)) same)⟩
  have plus : ∀ (ys : List signature.roles.Step) (j : Nat), Todo g r.map R j ys → j ≤ 4 * p + 1 + b →
      ys.length < Usize.max := by
    intro ys j ok le
    have := ok.length
    omega
  cases term : e.term
  case Grace inner _ _ =>
    simp only [term,children,Option.some.injEq] at parts
    subst parts
    obtain ⟨a,z,head,tail,sum⟩ := trees.uncons
    have pos := head.pos
    cases tail
    dsimp only
    step with stacked stack (by omega) as ⟨x1,pile⟩
    obtain ⟨ok,near⟩ := record {here with role := slot, callee := callee, marker := marker, blocked := blocked} rfl
    exact ⟨ok,near,later,_,_,.visit (q := 4*a-1) head (by omega) todo,pile,by omega,by omega⟩
  case Call function args =>
    simp only [term,children,Option.map_eq_some_iff] at parts
    obtain ⟨v,list,rfl⟩ := parts
    simp only [List.map_cons,arguments_fst] at trees
    obtain ⟨a,z,head,tail,sum⟩ := trees.uncons
    have pos := head.pos
    dsimp only [tagged] at head ⊢
    step with callable_ref w head.kept as ⟨o,known⟩
    step with slots_ref w known as ⟨kind⟩
    step with arguments_runs as ⟨arg⟩
    step with stacked stack (by omega) as ⟨x1,pile⟩
    have next : Todo g r.map R (1+4*z+b) (.Slot args 0#usize arg::xs) :=
      .slot list (by simpa using tail) todo
    step with stacked pile (plus _ _ next (by omega)) as ⟨x2,pile2⟩
    obtain ⟨ok,near⟩ := record {here with role := slot, callee := callee, marker := marker, blocked := blocked} rfl
    exact ⟨ok,near,later,_,_,.visit (q := 4*a-1) head (by omega) next,pile2,by omega,by omega⟩
  case Dot receiver member caller args fallback =>
    dsimp only
    obtain ⟨ok,near⟩ := record {here with role := slot, callee := callee, marker := marker, blocked := blocked} rfl
    have shape : ∃ a₁ a₂ a₃, Tree g r.map R a₁ receiver ∧ Tree g r.map R a₂ fallback ∧ a₁ + a₂ + a₃ = p ∧
        ∀ i, args = some i → ∃ v, g.rows.val[i.val]? = some v ∧ Trees g r.map R a₃ v.val := by
      cases args with
      | none =>
        simp only [term,children,Option.some.injEq] at parts
        subst parts
        obtain ⟨a,z,head,tail,sum⟩ := trees.uncons
        obtain ⟨a',z',head',tail',sum'⟩ := tail.uncons
        exact ⟨a,a',z',head,head',by omega,by simp⟩
      | some i =>
        simp only [term,children,Option.map_eq_some_iff] at parts
        obtain ⟨v,list,rfl⟩ := parts
        simp only [List.map_cons,arguments_fst] at trees
        obtain ⟨a,z,head,tail,sum⟩ := trees.uncons
        obtain ⟨a',z',head',tail',sum'⟩ := tail.uncons
        exact ⟨a,a',z',head,head',by omega,by rintro _ ⟨⟩; exact ⟨v,list,tail'⟩⟩
    obtain ⟨a₁,a₂,a₃,left,right,sum,rest⟩ := shape
    have pos₁ := left.pos
    have pos₂ := right.pos
    have free : c1.gates.entries.val.length < Usize.max := by omega
    step with edge_runs w q ok kept left right.kept
      (fun i eq => by obtain ⟨v,read,_⟩ := rest i eq; exact (List.getElem?_eq_some_iff.mp read).1) free
      as ⟨edge,c2,m2,good2,kin2,later2,asked2⟩
    step with at_fit good2.system kept.1 as ⟨here2,back2,low2,change2⟩
    refine via (fun z => ∃ ys j, Todo g r.map R j ys ∧ RustM4.Stack z ys ∧ j ≤ 1 + 4 * a₃ + b) ?_ ?_
    · cases args with
      | none => exact returns rfl ⟨xs,b,todo,stack,by omega⟩
      | some i =>
        obtain ⟨v,list,trees3⟩ := rest i rfl
        dsimp only
        step with stacked stack (by omega) as ⟨x1,pile⟩
        exact ⟨_,_,.slot list (by simpa using trees3) todo,pile,le_rfl⟩
    rintro x1 ⟨ys,j,todo1,pile1,le1⟩
    step with stacked pile1 (plus _ _ todo1 (by omega)) as ⟨x2,pile2⟩
    have todo2 : Todo g r.map R (4*a₂-1+j) (.Visit fallback .Callable::ys) := .visit right (by omega) todo1
    step with stacked pile2 (plus _ _ todo2 (by omega)) as ⟨x3,pile3⟩
    obtain ⟨fits,same⟩ := change2 {here2 with miss_guard := edge.guard, decisive := edge.decisive} low2
    exact ⟨⟨fits,good2.answers,good2.gates⟩,
      near.trans (kin2.trans (congrArg (fun y => ({c2 with system := y} : signature.Selection)) same)),
      later.trans later2,_,_,.visit left (q := 4*a₁-1) (by omega) todo2,pile3,by omega,by omega⟩
  case Capture | List | Select | Spread | Unary | Binary | Comparison =>
    dsimp only
    step with stacked stack (by omega) as ⟨x1,pile⟩
    obtain ⟨ok,near⟩ := record {here with role := slot, callee := callee, marker := marker, blocked := blocked} rfl
    exact ⟨ok,near,later,_,_,.children read parts (by have := trees.length; simp only [List.length_map] at this; omega) (by simpa using trees) todo,pile,by omega,by omega⟩
  all_goals
    obtain ⟨ok,near⟩ := record {here with role := slot, callee := callee, marker := marker, blocked := blocked} rfl
    refine returns rfl ?_
    exact ⟨ok,near,later,_,_,todo,stack,by omega,by dsimp only; omega⟩

attribute [scoped step] visit_runs

end RustM4.Configured.SourceChoosing
