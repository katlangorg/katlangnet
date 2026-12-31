import Proofs.M4.SourceScheduledResolutionAsideNames

/-! The name after a dot is the function of a call only when a spread
receiver has no member to select. That position is never read back. -/

namespace RustM4.Configured.SourceScheduledResolution.Aside

open RustM4 RustM4.ParserRoom Aeneas.Std katlang_kernel RustM3 parser RustM2 Access.Root
open expression
variable {a b c : raw.Tree} {s u v : parser.Stack} {x : Action} {p q : Parser}
  {n : raw.Node} {out : raw.Bundle} {id : raw.Chain}

variable {F : Nat → Prop}
theorem call_result {how args span} (run : expression.Parser.complete_call p how args span = .ok q)
    (ok : Valid F p) (saved : SupplyOk F p.tree how) : Valid F q := by
  rw [expression.Parser.complete_call.eq_def] at run
  cases how with
  | Call =>
    cases args
    · simp at run
    obtain ⟨_,_,run⟩ := returned run
    refine chained ok ?_ q run
    exact trivial
  | Member =>
    obtain ⟨_,_,run⟩ := returned run
    refine chained ok ?_ q run
    exact saved
  | SpreadReceiver =>
    obtain ⟨⟨_,_⟩,make,run⟩ := returned run
    obtain ⟨u,add,run⟩ := returned run
    obtain ⟨v,copy,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    have row := bundle (F := F) make
    have one := row.trans (put add (fun _ => saved.1.later row.grows))
    have move : Change F p.tree v := by
      cases args
      · cases Result.ok_injective copy
        exact one
      exact one.trans (extend copy)
    refine chained (p := {p with tree := v}) (ok.move move) ?_ q run
    exact trivial

theorem close_brackets {lhs items pos} (ok : Valid F p) (safe : ∀ i ∈ lhs, Inside F p.tree i) :
    Check F (expression.Parser.close_brackets p lhs items pos) := by
  intro q run
  rw [expression.Parser.close_brackets] at run
  obtain ⟨r,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  cases lhs with
  | none =>
    obtain ⟨_,_,run⟩ := returned run
    refine yield_node (p := {p with input := r}) ok ?_ q run
    exact trivial
  | some =>
    obtain ⟨_,_,run⟩ := returned run
    refine chained (p := {p with input := r}) ok ?_ q run
    exact safe _ rfl

theorem retired {pos} (ok : Valid F p) (safe : Inside F p.tree n) : Check F (expression.Parser.retired p n pos) := by
  intro q run
  rw [expression.Parser.retired] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨r,_,run⟩ := returned run
  obtain ⟨_,answer,run⟩ := returned run
  obtain ⟨⟨_,_⟩,make,run⟩ := returned run
  obtain ⟨u,add,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  have move := bundle (F := F) make
  have atId := last (p := {p with input := r}) ok answer
  have next := move.trans (put add (fun _ => atId.later move.grows))
  refine chained (p := {p with input := r,tree := u}) (ok.move next) ?_ q run
  exact safe.later next.grows

private theorem singleton {key span t} (safe : Safe F a)
    (create : raw.Tree.emit a (.Block key) (some span) 0#usize = .ok (n,b))
    (make : raw.Tree.bundle b = .ok (out,c)) (add : raw.Tree.put c out n = .ok t) :
    Change F a t := by
  obtain ⟨step,inside⟩ := emitted (F := F) create (fun _ => trivial)
  have row := bundle (F := F) make
  exact (step.trans row).trans (put add (fun _ => (inside safe).later row.grows))

theorem close_body {kind body start} (ok : Valid F p) (saved : DelimitedOk F p.tree kind) :
    Check F (expression.Parser.close_body p kind body start) := by
  intro q run
  rw [expression.Parser.close_body] at run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨r,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  cases kind with
  | Group =>
    obtain ⟨⟨_,_⟩,result,run⟩ := returned run
    cases Result.ok_injective run
    exact ok.store (group result)
  | Block =>
    refine yield_node (p := {p with input := r}) ok ?_ q run
    exact trivial
  | Arguments supp =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨v,args⟩,prep,run⟩ := returned run
    simp only [uncurry_apply_pair] at run
    have mid : Change F p.tree v := by
      split at prep
      · obtain ⟨⟨_,_⟩,node,prep⟩ := returned prep
        obtain ⟨⟨_,_⟩,make,prep⟩ := returned prep
        obtain ⟨_,add,prep⟩ := returned prep
        cases Result.ok_injective prep
        exact singleton ok.tree node make add
      obtain ⟨_,_,prep⟩ := returned prep
      cases Result.ok_injective prep
      exact .refl _
    exact call_result run (ok.move mid) (mid.supply saved)
  | Trailing supp =>
    obtain ⟨⟨_,_⟩,node,run⟩ := returned run
    obtain ⟨⟨_,_⟩,make,run⟩ := returned run
    obtain ⟨_,add,run⟩ := returned run
    have mid := singleton (F := F) ok.tree node make add
    exact call_result run (ok.move mid) (mid.supply saved)

theorem body {step} (ok : Valid F p) : Check F (Parser.body p step) := by
  intro q get
  rw [Parser.body] at get
  obtain ⟨_,push,get⟩ := returned get
  cases Result.ok_injective get
  exact ok.push push trivial

theorem scope {key place} (ok : Valid F p) :
    Check F (declarations.Parser.scope p key place) := by
  unfold declarations.Parser.scope
  repeat' first | (apply body; assumption) | operand_step

theorem allocate {written key} (get : raw.Tree.body a out written = .ok (key,b)) :
    Change F a b := by
  rw [raw.Tree.body] at get
  obtain ⟨⟨_,_⟩,make,get⟩ := returned get
  obtain ⟨_,_,get⟩ := returned get
  cases Result.ok_injective get
  exact (bundle make).trans (.same rfl rfl rfl)

theorem delimited {what} (ok : Valid F p) (safe : DelimitedOk F p.tree what) :
    Check F (expression.Parser.delimited p what) := by
  intro q get
  rw [expression.Parser.delimited] at get
  obtain ⟨⟨_,_⟩,_,get⟩ := returned get
  obtain ⟨⟨_,_⟩,_,get⟩ := returned get
  obtain ⟨⟨_,r⟩,_,get⟩ := returned get
  simp only [uncurry_apply_pair] at get
  split at get
  case isFalse => cases Result.ok_injective get;exact ok
  obtain ⟨_,_,get⟩ := returned get
  obtain ⟨⟨_,_⟩,make,get⟩ := returned get
  obtain ⟨⟨_,t⟩,create,get⟩ := returned get
  obtain ⟨_,push,get⟩ := returned get
  have move := (bundle (F := F) make).trans (allocate create)
  have wait := expr (p := {p with input := r,tree := t}) (ok.move move)
    (by exact move.delimited safe) push
  split at get <;> exact scope wait q get

theorem brackets {lhs : Option raw.Node} (ok : Valid F p) (safe : ∀ i ∈ lhs, Inside F p.tree i) :
    Check F (expression.Parser.brackets p lhs) := by
  intro q get
  rw [expression.Parser.brackets] at get
  obtain ⟨⟨_,_⟩,_,get⟩ := returned get
  obtain ⟨⟨_,r⟩,_,get⟩ := returned get
  simp only [uncurry_apply_pair] at get
  split at get
  case isFalse => cases Result.ok_injective get;exact ok
  obtain ⟨⟨_,t⟩,make,get⟩ := returned get
  obtain ⟨_,push,get⟩ := returned get
  have move := bundle (F := F) make
  have wait := expr (p := {p with input := r,tree := t}) (ok.move move)
    (by exact fun _ mem => (safe _ mem).later move.grows) push
  obtain ⟨_,_,get⟩ := returned get
  split at get
  · cases Result.ok_injective get;exact wait
  exact expr wait (by trivial) get

theorem arguments {how} (ok : Valid F p) (safe : SupplyOk F p.tree how) :
    Check F (expression.Parser.arguments p how) := by
  intro q get
  rw [expression.Parser.arguments] at get
  obtain ⟨_,_,get⟩ := returned get
  split at get <;> exact delimited ok (by exact safe) q get

theorem strip (p : Parser) (safe : Safe F p.tree) : ∀ i,
    Returns (fun j => Inside F p.tree i → Inside F p.tree j)
      (expression.Parser.strip_spreads_loop p i) := by
  apply expression.Parser.strip_spreads_loop.fixpoint_induct p
    (motive := fun loop => ∀ i, Returns (fun j => Inside F p.tree i → Inside F p.tree j) (loop i))
  · frame_admissible
  intro loop ih i j run here
  dsimp only at run
  obtain ⟨e,get,run⟩ := returned run
  have shape := safe.nodes _ e (read get) here.2
  cases h : e.form <;> rw [h] at run shape
  case Spread => exact ih _ j run shape
  all_goals cases Result.ok_injective run; exact here

theorem operand {issue i} (run : expression.Parser.operand p n issue = .ok (i,q))
    (safe : Safe F p.tree) (here : Inside F p.tree n) :
    q.tree = p.tree ∧ q.stack = p.stack ∧ q.result = p.result ∧ Inside F p.tree i := by
  unfold expression.Parser.operand at run
  obtain ⟨e,get,run⟩ := returned run
  have shape := safe.nodes _ e (read get) here.2
  cases h : e.form <;> rw [h] at run shape
  case Spread =>
    obtain ⟨r,_,run⟩ := returned run
    obtain ⟨_,step,run⟩ := returned run
    cases Result.ok_injective run
    exact ⟨rfl,rfl,rfl,strip {p with input := r} safe _ _ step shape⟩
  all_goals cases Result.ok_injective run; exact ⟨rfl,rfl,rfl,here⟩

theorem negate {op} (ok : Valid F p) : Check F (expression.Parser.negate p op) := by
  intro q get
  rw [expression.Parser.negate] at get
  obtain ⟨_,answer,get⟩ := returned get
  obtain ⟨⟨_,u⟩,call,get⟩ := returned get
  obtain ⟨_,_,get⟩ := returned get
  obtain ⟨_,_,get⟩ := returned get
  obtain ⟨tree,stack,result,atId⟩ := operand call ok.tree (last ok answer)
  refine yield_node ?_ ?_ q get
  · show Valid F u
    rwa [Valid,tree,stack,result]
  rw [tree]
  exact atId

theorem binary {left op} (ok : Valid F p) (here : Inside F p.tree left) :
    Check F (expression.Parser.binary p left op) := by
  intro q get
  rw [expression.Parser.binary] at get
  obtain ⟨_,_,get⟩ := returned get
  obtain ⟨⟨_,u⟩,first,get⟩ := returned get
  obtain ⟨_,answer,get⟩ := returned get
  obtain ⟨_,_,get⟩ := returned get
  obtain ⟨⟨v,_,_⟩,branch,get⟩ := returned get
  have same : v = u := by
    split at branch
    · obtain ⟨_,_,branch⟩ := returned branch
      obtain ⟨_,_,branch⟩ := returned branch
      obtain ⟨_,_,branch⟩ := returned branch
      exact (congrArg Prod.fst (Result.ok_injective branch)).symm
    exact (congrArg Prod.fst (Result.ok_injective branch)).symm
  subst v
  obtain ⟨⟨_,z⟩,second,get⟩ := returned get
  obtain ⟨_,_,get⟩ := returned get
  obtain ⟨_,_,get⟩ := returned get
  obtain ⟨_,_,get⟩ := returned get
  obtain ⟨t,s,r,lhs⟩ := operand first ok.tree here
  have mid : Valid F u := by rwa [Valid,t,s,r]
  obtain ⟨t',s',r',rhs⟩ := operand second mid.tree (last mid answer)
  have valid : Valid F z := by rwa [Valid,t',s',r']
  refine chained valid ?_ q get
  rw [t']
  exact ⟨by rw [t]; exact lhs,rhs⟩

theorem spread (ok : Valid F p) (here : Inside F p.tree n) : Check F (expression.Parser.postfix_spread p n) := by
  intro q get
  rw [expression.Parser.postfix_spread.eq_def] at get
  obtain ⟨_,_,get⟩ := returned get
  obtain ⟨⟨_,r⟩,_,get⟩ := returned get
  obtain ⟨_,_,get⟩ := returned get
  split at get
  · obtain ⟨_,_,get⟩ := returned get
    refine chained (p := {p with input := r}) ok ?_ q get
    exact here
  obtain ⟨_,_,get⟩ := returned get
  obtain ⟨_,_,get⟩ := returned get
  obtain ⟨_,_,get⟩ := returned get
  obtain ⟨_,_,get⟩ := returned get
  cases Result.ok_injective get
  exact ok

theorem unary (ok : Valid F p) : Check F (expression.Parser.unary p) := by
  unfold expression.Parser.unary expression.Parser.after_token expression.Parser.placeholder
  repeat' first
    | (apply negate; assumption)
    | (apply sequence <;> [(apply yield_node <;> first | assumption | exact True.intro); intro _ _])
    | operand_step

theorem power (ok : Valid F p) : Check F (expression.Parser.power p) := by
  intro q run
  rw [expression.Parser.power] at run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  case isFalse => cases Result.ok_injective run;exact ok
  obtain ⟨_,_,run⟩ := returned run
  split at run
  case isFalse => cases Result.ok_injective run;exact ok
  obtain ⟨_,answer,run⟩ := returned run
  obtain ⟨⟨_,r⟩,_,run⟩ := returned run
  obtain ⟨_,save,run⟩ := returned run
  have wait := expr (p := {p with input := r}) ok (by exact last ok answer) save
  exact expr wait (by trivial) run

theorem operators {min} (ok : Valid F p) : Check F (expression.Parser.operators p min) := by
  intro q run
  rw [expression.Parser.operators] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run;exact ok
  split at run
  · cases Result.ok_injective run;exact ok
  obtain ⟨_,_,run⟩ := returned run
  split at run
  case isFalse => cases Result.ok_injective run;exact ok
  obtain ⟨lhs,answer,run⟩ := returned run
  obtain ⟨⟨_,r⟩,_,run⟩ := returned run
  obtain ⟨mid,save,run⟩ := returned run
  have wait := expr (p := {p with input := r}) ok (by trivial) save
  have valid : Inside F mid.tree lhs := by
    rw [Parser.expression] at save
    obtain ⟨_,_,save⟩ := returned save
    cases Result.ok_injective save
    exact last (p := p) ok answer
  obtain ⟨v,push,run⟩ := returned run
  have ready : Valid F v := by
    split at push <;> exact expr wait (by exact valid) push
  obtain ⟨_,_,run⟩ := returned run
  exact expr ready (by trivial) run

theorem compare {left prev depth op} (ok : Valid F p) (inside : Inside F p.tree left) :
    Check F (expression.Parser.comparison p left prev depth op) := by
  intro q run
  rw [expression.Parser.comparison.eq_def] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨r,t,w,c,s,o,lhs,_,_⟩,first,run⟩ := returned run
  have mid : State F t s o ∧ Inside F t lhs := by
    cases prev
    · obtain ⟨⟨_,u⟩,get,first⟩ := returned first
      obtain ⟨⟨_,_⟩,make,first⟩ := returned first
      obtain ⟨_,_,first⟩ := returned first
      cases Result.ok_injective first
      obtain ⟨tree,stack,result,lhs⟩ := operand get ok.tree inside
      have valid : Valid F u := by rwa [Valid,tree,stack,result]
      have row := chain (F := F) make
      rw [← tree] at lhs
      exact ⟨valid.move row,lhs.later row.grows⟩
    cases Result.ok_injective first
    exact ⟨ok,inside⟩
  obtain ⟨_,answer,run⟩ := returned run
  obtain ⟨⟨_,u⟩,get,run⟩ := returned run
  obtain ⟨a,add,run⟩ := returned run
  obtain ⟨tree,stack,result,rhs⟩ := operand get mid.1.tree (last (by exact mid.1) answer)
  have valid : Valid F u := by rw [Valid,tree,stack,result];exact mid.1
  have write := link (F := F) add (fun _ => by rw [tree];exact rhs)
  have wait := valid.move write
  have live : Inside F a lhs := mid.2.later (by rw [←show u.tree = t from tree];exact write.grows)
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  case' isTrue =>
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      obtain ⟨j,save,run⟩ := returned run
      have pending : Valid F j := by
        refine schedule ?_ ?_ j save
        · exact wait
        exact live
      exact expr pending (by trivial) run
  all_goals exact chained (p := {u with tree := a}) wait (by exact live) _ run

theorem more {lines} (ok : Valid F p) : Check F (expression.Parser.more p out lines) := by
  intro q run
  rw [expression.Parser.more.eq_def] at run
  obtain ⟨_,answer,run⟩ := returned run
  obtain ⟨t,putAt,run⟩ := returned run
  have next := ok.move (put putAt (fun _ => last ok answer))
  refine (show Check F _ from ?_) q run
  repeat' operand_step

end RustM4.Configured.SourceScheduledResolution.Aside
