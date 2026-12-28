import KatLangArityLaws

/-! The canonical validation as a walk. A canonical tree is read place by
place, in written order, and the validation is the first rule that a place
breaks. Everything here speaks of the canonical model alone. -/

namespace RustM4.CoreTree

open KatLang

abbrev Core := Except AdmissionViolation Unit

/-- What stands at one place of a tree. A leaf holds the patterns of a
head, which have no parts of their own. -/
inductive Item where
  | expr (e : Expr)
  | rows (es : List Expr)
  | body (a : Algorithm)
  | level (s : ScopeCtx)
  | leaf

structure Job where
  item : Item
  chain : List Algorithm
  title : Ident

/-- Nothing around a loaded module reaches it. -/
def outer (a : Algorithm) (c : List Algorithm) : List Algorithm := if a.isModuleRoot then [] else c

def inner (a : Algorithm) (c : List Algorithm) : List Algorithm := outer a c ++ [a]

abbrev plain : Ident := "conditional"

def terms : Expr → List Item
  | .algorithmExpr a => [.body a]
  | .unary _ e | .sequenceSpread e => [.expr e]
  | .binary _ a b => [.expr a,.expr b]
  | .comparison e ls => .expr e :: ls.map fun l => .expr l.operand
  | .index e es => [.expr e,.rows es]
  | .listLiteral es | .capture es => [.rows es]
  | .call f es => [.expr f,.rows es]
  | .dotMember t _ f args => .expr t :: .expr f :: args.toList.map .rows
  | _ => []

def above (s : Option ScopeCtx) : List Job := s.toList.map fun s => ⟨.level s,[],plain⟩

def members (c : List Algorithm) (ps : List PropDef) : List Job :=
  ps.map fun p => ⟨.body p.alg,c,p.name⟩

def payload (a : Algorithm) (c : List Algorithm) (t : Ident) : List Job :=
  match a with
  | .mk _ _ _ _ out _ => [⟨.rows out,c,t⟩,⟨.leaf,c,t⟩]
  | .builtin _ => [⟨.rows [],c,t⟩,⟨.leaf,c,t⟩]
  | .conditional _ _ bs _ => bs.flatMap fun b => [⟨.leaf,c,t⟩,⟨.body b.body,c,t⟩]
  | .alias _ _ _ e _ _ => [⟨.expr e,c,t⟩]

/-- The places directly below a place, in written order. -/
def below (j : Job) : List Job :=
  match j.item with
  | .expr e => (terms e).map fun x => ⟨x,j.chain,plain⟩
  | .rows es => es.map fun e => ⟨.expr e,j.chain,j.title⟩
  | .body a => ⟨.rows a.opens,inner a j.chain,j.title⟩ ::
      (members (inner a j.chain) a.props ++ payload a (inner a j.chain) j.title ++ above a.parent)
  | .level s => ⟨.rows s.opens,s.staticChain,plain⟩ ::
      (members s.staticChain s.props ++ above s.parent)
  | .leaf => []

theorem terms_less {e : Expr} {x : Item} (h : x ∈ terms e) : sizeOf x < sizeOf (Item.expr e) := by
  have item (e : Expr) : sizeOf (Item.expr e) = 1 + sizeOf e := rfl
  have rows (es : List Expr) : sizeOf (Item.rows es) = 1 + sizeOf es := rfl
  have body (a : Algorithm) : sizeOf (Item.body a) = 1 + sizeOf a := rfl
  cases e <;> simp only [terms,List.mem_cons,List.not_mem_nil,or_false,List.mem_map] at h
  case algorithmExpr a => subst h; simp [item,body]
  case unary =>
    subst h
    simp only [item,Expr.unary.sizeOf_spec]
    omega
  case sequenceSpread => subst h; simp [item]
  case binary => rcases h with rfl|rfl <;> simp [item] <;> omega
  case comparison =>
    rcases h with rfl|⟨l,mem,rfl⟩
    · simp [item]
      omega
    · have := List.sizeOf_lt_of_mem mem
      have := ComparisonLink.sizeOf_operand_lt l
      simp [item]
      omega
  case index => rcases h with rfl|rfl <;> simp [item,rows] <;> omega
  case listLiteral => subst h; simp [item,rows]
  case capture => subst h; simp [item,rows]
  case call => rcases h with rfl|rfl <;> simp [item,rows] <;> omega
  case dotMember t n f args =>
    rcases h with rfl|rfl|⟨es,mem,rfl⟩
    · simp [item]
      omega
    · simp [item]
      omega
    · cases args with
      | none => cases mem
      | some args =>
        rw [Option.toList_some,List.mem_singleton] at mem
        subst mem
        simp [item,rows]
        omega

theorem below_less {j y : Job} (h : y ∈ below j) : sizeOf y.item < sizeOf j.item := by
  have item (e : Expr) : sizeOf (Item.expr e) = 1 + sizeOf e := rfl
  have rows (es : List Expr) : sizeOf (Item.rows es) = 1 + sizeOf es := rfl
  have body (a : Algorithm) : sizeOf (Item.body a) = 1 + sizeOf a := rfl
  have level (s : ScopeCtx) : sizeOf (Item.level s) = 1 + sizeOf s := rfl
  have leaf : sizeOf Item.leaf = 1 := rfl
  have prop {c : List Algorithm} {ps : List PropDef} {y : Job} (h : y ∈ members c ps) :
      sizeOf y.item < 1 + sizeOf ps := by
    obtain ⟨p,mem,rfl⟩ := List.mem_map.mp h
    have := List.sizeOf_lt_of_mem mem
    have := PropDef.sizeOf_alg_lt p
    simp only [body]
    omega
  have up {s : Option ScopeCtx} {y : Job} (h : y ∈ above s) : sizeOf y.item < 1 + sizeOf s := by
    obtain ⟨t,mem,rfl⟩ := List.mem_map.mp h
    cases s with
    | none => cases mem
    | some s =>
      rw [Option.toList_some,List.mem_singleton] at mem
      subst mem
      simp only [level,Option.some.sizeOf_spec]
      omega
  obtain ⟨it,c,t⟩ := j
  cases it with
  | expr e =>
    obtain ⟨x,mem,rfl⟩ := List.mem_map.mp h
    exact terms_less mem
  | rows es =>
    obtain ⟨e,mem,rfl⟩ := List.mem_map.mp h
    have := List.sizeOf_lt_of_mem mem
    simp only [item,rows]
    omega
  | leaf => cases h
  | level s =>
    obtain ⟨p,ps,op,pr,out,bs,act,id⟩ := s
    simp only [below,List.mem_cons,List.mem_append,ScopeCtx.opens,
      ScopeCtx.props,ScopeCtx.parent] at h
    rcases h with rfl|h|h
    · simp only [rows,level,ScopeCtx.mk.sizeOf_spec]
      omega
    · have := prop h
      simp only [level,ScopeCtx.mk.sizeOf_spec]
      omega
    · have := up h
      simp only [level,ScopeCtx.mk.sizeOf_spec]
      omega
  | body a =>
    cases a with
    | mk p ps op pr out id =>
      simp only [below,payload,List.mem_cons,List.mem_append,List.not_mem_nil,or_false,
        Algorithm.opens,Algorithm.props,Algorithm.parent] at h
      rcases h with rfl|(h|(rfl|rfl))|h
      · simp only [rows,body,Algorithm.mk.sizeOf_spec]
        omega
      · have := prop h
        simp only [body,Algorithm.mk.sizeOf_spec]
        omega
      · simp only [rows,body,Algorithm.mk.sizeOf_spec]
        omega
      · simp only [leaf,body,Algorithm.mk.sizeOf_spec]
        omega
      · have := up h
        simp only [body,Algorithm.mk.sizeOf_spec]
        omega
    | builtin b =>
      simp only [below,payload,members,above,List.mem_cons,List.mem_append,List.not_mem_nil,or_false,
        Algorithm.opens,Algorithm.props,Algorithm.parent,List.map_nil,Option.toList_none,
        false_or] at h
      have : 0 < sizeOf b := by cases b <;> decide
      rcases h with rfl|rfl|rfl
      · simp only [rows,body,Algorithm.builtin.sizeOf_spec,List.nil.sizeOf_spec]
        omega
      · simp only [rows,body,Algorithm.builtin.sizeOf_spec,List.nil.sizeOf_spec]
        omega
      · simp only [leaf,body,Algorithm.builtin.sizeOf_spec]
        omega
    | conditional p op bs id =>
      simp only [below,payload,members,List.mem_cons,List.mem_append,List.not_mem_nil,or_false,
        Algorithm.opens,Algorithm.props,Algorithm.parent,List.map_nil,false_or,
        List.mem_flatMap] at h
      rcases h with rfl|⟨b,mem,rfl|rfl⟩|h
      · simp only [rows,body,Algorithm.conditional.sizeOf_spec]
        omega
      · simp only [leaf,body,Algorithm.conditional.sizeOf_spec]
        omega
      · have := List.sizeOf_lt_of_mem mem
        have := CondBranch.sizeOf_body_lt b
        simp only [body,Algorithm.conditional.sizeOf_spec]
        omega
      · have := up h
        simp only [body,Algorithm.conditional.sizeOf_spec]
        omega
    | «alias» p op pr e id r =>
      simp only [below,payload,List.mem_cons,List.mem_append,List.not_mem_nil,or_false,
        Algorithm.opens,Algorithm.props,Algorithm.parent] at h
      rcases h with rfl|(h|rfl)|h
      · simp only [rows,body,Algorithm.alias.sizeOf_spec]
        omega
      · have := prop h
        simp only [body,Algorithm.alias.sizeOf_spec]
        omega
      · simp only [item,body,Algorithm.alias.sizeOf_spec]
        omega
      · have := up h
        simp only [body,Algorithm.alias.sizeOf_spec]
        omega

/-- A place, then everything below it. -/
def jobs (j : Job) : List Job := j :: (below j).attach.flatMap fun ⟨y,_⟩ => jobs y
termination_by sizeOf j.item
decreasing_by exact below_less ‹_›

theorem jobs_eq (j : Job) : jobs j = j :: (below j).flatMap jobs := by
  rw [jobs]
  congr 1
  rw [List.flatMap_subtype (g := jobs) (fun _ _ => rfl)]
  simp

theorem climb {P : Job → Prop} (step : ∀ j, (∀ y ∈ below j, P y) → P j) (j : Job) : P j :=
  step j fun y _ => climb step y
termination_by sizeOf j.item
decreasing_by exact below_less ‹_›

theorem jobs_self (j : Job) : j ∈ jobs j := by
  rw [jobs_eq]
  exact List.mem_cons_self

theorem jobs_below {r j y : Job} (mem : j ∈ jobs r) (h : y ∈ below j) : y ∈ jobs r := by
  revert mem
  induction r using climb with
  | step r ih =>
    intro mem
    rw [jobs_eq] at mem ⊢
    rcases List.mem_cons.mp mem with rfl|mem
    · exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨y,h,jobs_self y⟩)
    · obtain ⟨z,there,mem⟩ := List.mem_flatMap.mp mem
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨z,there,ih z there mem⟩)

/-! The first error of a list. -/

def each {α : Type} (f : α → Core) : List α → Core
  | [] => .ok ()
  | x::xs => f x >>= fun _ => each f xs

theorem each_append {α : Type} (f : α → Core) (xs ys : List α) :
    each f (xs ++ ys) = (each f xs >>= fun _ => each f ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,each,ih,bind_assoc]

theorem each_map {α β : Type} (f : β → Core) (h : α → β) (xs : List α) :
    each f (xs.map h) = each (fun x => f (h x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,each,ih]

theorem each_one {α : Type} (f : α → Core) (x : α) : each f [x] = f x := by
  simp only [each]
  cases f x <;> rfl

theorem for_each {α : Type} (f : α → Core) (xs : List α) :
    (forIn xs PUnit.unit fun x _ => (do f x; pure (ForInStep.yield PUnit.unit) : Except _ _)) =
      each f xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons,each,←ih]
    cases f x <;> rfl

theorem form_each {α : Type} (f : α → Core) (xs : List α) : xs.forM f = each f xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [each,←ih]
    rfl

end RustM4.CoreTree
