import Proofs.M4.CorePlaces

/-! A tree whose algorithms and properties carry shared identities, and
whose supplied levels carry one host token each, passes the incoming
check, the identification and the token check without a change. -/

namespace RustM4.CoreTree

open KatLang

def Stamped (id : Option PropertyIdentity) : Prop := ∃ n, id = some (.shared n)

/-- The identities that a submission gives to its own parts. -/
def Prepared : Item → Prop
  | .body (.builtin _) => True
  | .body a => Stamped a.declarationId ∧ ∀ p ∈ a.props, Stamped p.identity
  | .level (.mk _ _ _ ps out bs act id) => out = [] ∧ bs = [] ∧ act = none ∧
      (∃ q, id = some (.host q)) ∧ ∀ p ∈ ps, Stamped p.identity
  | _ => True

/-! What an induction over the parts gives for each kind of item. -/

section
variable {P : Item → Prop}

theorem expr_parts {e : Expr} (h : ∀ y ∈ parts (.expr e), P y) : ∀ y ∈ terms e, P y := by
  simpa [parts,below] using h

theorem rows_parts {es : List Expr} (h : ∀ y ∈ parts (.rows es), P y) : ∀ e ∈ es, P (.expr e) := by
  simpa [parts,below] using h

theorem above_part {s : Option ScopeCtx} {xs : List Item}
    (h : ∀ y ∈ xs ++ (above s).map (·.item), P y) : ∀ t, s = some t → P (.level t) := by
  rintro t rfl
  exact h _ (by simp [above])

theorem level_parts {s : ScopeCtx} (h : ∀ y ∈ parts (.level s), P y) :
    P (.rows s.opens) ∧ (∀ p ∈ s.props, P (.body p.alg)) ∧ ∀ t, s.parent = some t → P (.level t) := by
  refine ⟨h _ (by simp [parts,below]),fun p mem => h _ ?_,fun t eq => h _ ?_⟩
  · simp only [parts,below,members,List.map_cons,List.map_append,List.map_map]
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨p,mem,rfl⟩))
  · simp [parts,below,above,eq]

theorem body_parts {a : Algorithm} (h : ∀ y ∈ parts (.body a), P y) :
    P (.rows a.opens) ∧ (∀ p ∈ a.props, P (.body p.alg)) ∧ (∀ t, a.parent = some t → P (.level t)) ∧
      match a with
      | .mk _ _ _ _ out _ => P (.rows out)
      | .conditional _ _ bs _ => ∀ b ∈ bs, P (.body b.body)
      | .alias _ _ _ e _ _ => P (.expr e)
      | .builtin _ => True := by
  refine ⟨h _ (by simp [parts,below]),fun p mem => h _ ?_,fun t eq => h _ ?_,?_⟩
  · simp only [parts,below,members,List.map_cons,List.map_append,List.map_map]
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨p,mem,rfl⟩)))
  · simp [parts,below,above,eq]
  · cases a with
    | mk | «alias» => exact h _ (by simp [parts,below,payload])
    | builtin => trivial
    | conditional p op bs id =>
      intro b mem
      refine h _ ?_
      simp only [parts,below,payload,List.map_cons,List.map_append,List.map_flatMap]
      exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨b,mem,by simp⟩)))
end

/-! The incoming check. -/

def active : Item → Bool
  | .expr e => e.holdsActivatedHostLevel
  | .rows es => es.any Expr.holdsActivatedHostLevel
  | .body a => a.holdsActivatedHostLevel
  | .level s => ScopeCtx.parentHoldsActivatedHostLevel (some s)
  | .leaf => false

theorem none_active {α : Type} {f : α → Bool} {xs : List α} (h : ∀ x ∈ xs, f x = false) :
    (xs.map f).any id = false := by
  simpa using h

theorem above_active {p : Option ScopeCtx} (h : ∀ t, p = some t → active (.level t) = false) :
    ScopeCtx.parentHoldsActivatedHostLevel p = false := by
  cases p with
  | none => rw [ScopeCtx.parentHoldsActivatedHostLevel]
  | some s => exact h s rfl

theorem rows_active {es : List Expr} (h : active (.rows es) = false) :
    (es.map Expr.holdsActivatedHostLevel).any id = false :=
  none_active (by simpa [active] using h)

theorem inactive (x : Item) : (∀ y ∈ places x, Prepared y) → active x = false := by
  induction x using grow with
  | step x ih =>
    intro all
    have h : ∀ y ∈ parts x, active y = false := fun y mem =>
      ih y mem fun z there => all z (places_part mem there)
    have here := all x (places_self x)
    clear ih all
    cases x with
    | leaf => rfl
    | rows es => simpa [active] using rows_parts h
    | expr e =>
      have h := expr_parts h
      rw [active,Expr.holdsActivatedHostLevel.eq_def]
      cases e with
      | dotMember t n f args => cases args <;> simp_all [terms,active]
      | _ => simp_all [terms,active]
    | level s =>
      obtain ⟨opens,props,up⟩ := level_parts h
      obtain ⟨p,ps,op,pr,out,bs,act,id⟩ := s
      obtain ⟨rfl,rfl,rfl,_,_⟩ := here
      have one : ScopeCtx.parentHoldsActivatedHostLevel p = false := above_active up
      have two : (op.map Expr.holdsActivatedHostLevel).any _root_.id = false := rows_active opens
      have three : (pr.map fun p => p.alg.holdsActivatedHostLevel).any _root_.id = false :=
        none_active props
      rw [active,ScopeCtx.parentHoldsActivatedHostLevel.eq_def]
      simp only [one,two,three]
      rfl
    | body a =>
      obtain ⟨opens,props,up,payload⟩ := body_parts h
      rw [active,Algorithm.holdsActivatedHostLevel.eq_def]
      cases a with
      | builtin b => rfl
      | mk p ps op pr out id =>
        have one : ScopeCtx.parentHoldsActivatedHostLevel p = false := above_active up
        have two : (op.map Expr.holdsActivatedHostLevel).any _root_.id = false := rows_active opens
        have three : (pr.map fun p => p.alg.holdsActivatedHostLevel).any _root_.id = false :=
          none_active props
        have four : (out.map Expr.holdsActivatedHostLevel).any _root_.id = false :=
          rows_active payload
        simp only [one,two,three,four]
        rfl
      | conditional p op bs id =>
        have one : ScopeCtx.parentHoldsActivatedHostLevel p = false := above_active up
        have two : (op.map Expr.holdsActivatedHostLevel).any _root_.id = false := rows_active opens
        have three : (bs.map fun b => b.body.holdsActivatedHostLevel).any _root_.id = false :=
          none_active payload
        simp only [one,two,three]
        rfl
      | «alias» p op pr e id r =>
        have one : ScopeCtx.parentHoldsActivatedHostLevel p = false := above_active up
        have two : (op.map Expr.holdsActivatedHostLevel).any _root_.id = false := rows_active opens
        have three : (pr.map fun p => p.alg.holdsActivatedHostLevel).any _root_.id = false :=
          none_active props
        have four : e.holdsActivatedHostLevel = false := payload
        simp only [one,two,three,four]
        rfl

/-! The identification. -/

/-- A step of the identification that gives this value from every counter. -/
def Steady {α : Type} (c : StateM Nat α) (a : α) : Prop := ∀ n, (c.run n).1 = a

theorem Steady.pure {α : Type} (a : α) : Steady (Pure.pure a) a := fun _ => rfl

theorem Steady.bind {α β : Type} {c : StateM Nat α} {f : α → StateM Nat β} {a : α} {b : β}
    (h : Steady c a) (h' : Steady (f a) b) : Steady (c >>= f) b := by
  intro n
  change ((f (c.run n).1).run (c.run n).2).1 = b
  rw [h n]
  exact h' _

theorem Steady.list {α : Type} {f : α → StateM Nat α} {xs : List α}
    (h : ∀ x ∈ xs, Steady (f x) x) : Steady (xs.mapM f) xs := by
  induction xs with
  | nil => rw [List.mapM_nil]; exact .pure _
  | cons x xs ih =>
    rw [List.mapM_cons]
    exact (h x List.mem_cons_self).bind
      ((ih fun y mem => h y (List.mem_cons_of_mem _ mem)).bind (.pure _))

theorem Steady.map {α β : Type} {c : StateM Nat α} {a : α} (h : Steady c a) (f : α → β) :
    Steady (f <$> c) (f a) := by
  intro n
  change f (c.run n).1 = f a
  rw [h n]

def Fixed : Item → Prop
  | .expr e => Steady (identifyPropertyExpr e) e
  | .rows es => Steady (es.mapM identifyPropertyExpr) es
  | .body a => Steady (identifyPropertyAlgorithm a) a
  | .level s => Steady (identifyPropertyScope s) s
  | .leaf => True

theorem fixed_members {ps : List PropDef} (marks : ∀ p ∈ ps, Stamped p.identity)
    (h : ∀ p ∈ ps, Steady (identifyPropertyAlgorithm p.alg) p.alg) :
    Steady (ps.mapM identifyPropertyDefinition) ps := by
  refine .list fun p mem => ?_
  obtain ⟨n,eq⟩ := marks p mem
  rw [identifyPropertyDefinition]
  refine Steady.bind (a := .shared n) ?_ ((h p mem).bind ?_)
  · intro k
    rw [eq]
    rfl
  · intro k
    obtain ⟨m,a,b,c,id,r⟩ := p
    cases eq
    rfl

theorem fixed_arms {bs : List CondBranch} (h : ∀ b ∈ bs, Fixed (.body b.body)) :
    Steady (bs.mapM fun b => do
      let body ← identifyPropertyAlgorithm b.body
      return { b with body := body }) bs :=
  .list fun b mem => Steady.bind (h b mem) (by cases b; exact .pure _)

theorem fixed_links {ls : List ComparisonLink} (h : ∀ l ∈ ls, Fixed (.expr l.operand)) :
    Steady (ls.mapM fun l => do
      let operand ← identifyPropertyExpr l.operand
      return { l with operand := operand }) ls :=
  .list fun l mem => Steady.bind (h l mem) (by cases l; exact .pure _)

theorem fixed (x : Item) : (∀ y ∈ places x, Prepared y) → Fixed x := by
  induction x using grow with
  | step x ih =>
    intro all
    have h : ∀ y ∈ parts x, Fixed y := fun y mem =>
      ih y mem fun z there => all z (places_part mem there)
    have here := all x (places_self x)
    clear ih all
    cases x with
    | leaf => trivial
    | rows es => exact .list (rows_parts h)
    | expr e =>
      have h := expr_parts h
      rw [Fixed,identifyPropertyExpr.eq_def]
      cases e with
      | param | num | stringLiteral | boolLiteral | resolve | emptySequence => exact .pure _
      | unary o e | sequenceSpread e | algorithmExpr e =>
        exact Steady.bind (h _ List.mem_cons_self) (.pure _)
      | listLiteral es | capture es => exact Steady.bind (h (.rows es) List.mem_cons_self) (.pure _)
      | binary o a b =>
        exact Steady.bind (h (.expr a) (by simp [terms])) (Steady.bind (h (.expr b) (by simp [terms])) (.pure _))
      | comparison e ls =>
        exact Steady.bind (h (.expr e) (by simp [terms])) (Steady.bind
          (fixed_links fun l mem => h _ (by simp only [terms,List.mem_cons,List.mem_map]; exact .inr ⟨l,mem,rfl⟩)) (.pure _))
      | index e es | call e es =>
        exact Steady.bind (h (.expr e) (by simp [terms])) (Steady.bind (h (.rows es) (by simp [terms])) (.pure _))
      | dotMember t n f args =>
        refine Steady.bind (h (.expr t) (by simp [terms])) (Steady.bind (h (.expr f) (by simp [terms])) ?_)
        cases args with
        | none => exact Steady.bind (.pure none) (.pure _)
        | some es => exact Steady.bind (Steady.map (h (.rows es) (by simp [terms])) some) (.pure _)
    | level s =>
      obtain ⟨opens,props,up⟩ := level_parts h
      obtain ⟨p,ps,op,pr,out,bs,act,id⟩ := s
      obtain ⟨rfl,rfl,rfl,_,marks⟩ := here
      rw [Fixed,identifyPropertyScope.eq_def]
      cases p with
      | none =>
        refine Steady.bind (.pure none) (Steady.bind opens (Steady.bind (fixed_members marks props) ?_))
        exact Steady.bind (.list (xs := []) (by simp)) (Steady.bind (.list (xs := []) (by simp)) (.pure _))
      | some s =>
        refine Steady.bind (Steady.map (up s rfl) some)
          (Steady.bind opens (Steady.bind (fixed_members marks props) ?_))
        exact Steady.bind (.list (xs := []) (by simp)) (Steady.bind (.list (xs := []) (by simp)) (.pure _))
    | body a =>
      obtain ⟨opens,props,up,payload⟩ := body_parts h
      rw [Fixed,identifyPropertyAlgorithm.eq_def]
      have id {a : Algorithm} (h : Stamped a.declarationId) : ∃ n, a.declarationId = some (.shared n) ∧
          Steady (modifyGet (preparedAlgorithmIdentity a.declarationId)) (.shared n) := by
        obtain ⟨n,eq⟩ := h
        exact ⟨n,eq,fun k => by rw [eq]; rfl⟩
      cases a with
      | builtin b => exact fun n => rfl
      | mk p ps op pr out id' =>
        obtain ⟨n,rfl,step⟩ := id here.1
        refine step.bind ?_
        cases p with
        | none => exact Steady.bind (.pure none) (Steady.bind opens
            (Steady.bind (fixed_members here.2 props) (Steady.bind payload (.pure _))))
        | some s => exact Steady.bind (Steady.map (up s rfl) some) (Steady.bind opens
            (Steady.bind (fixed_members here.2 props) (Steady.bind payload (.pure _))))
      | conditional p op bs id' =>
        obtain ⟨n,rfl,step⟩ := id here.1
        refine step.bind ?_
        cases p with
        | none => exact Steady.bind (.pure none) (Steady.bind opens
            (Steady.bind (fixed_arms payload) (.pure _)))
        | some s => exact Steady.bind (Steady.map (up s rfl) some) (Steady.bind opens
            (Steady.bind (fixed_arms payload) (.pure _)))
      | «alias» p op pr e id' r =>
        obtain ⟨n,rfl,step⟩ := id here.1
        refine step.bind ?_
        cases p with
        | none => exact Steady.bind (.pure none) (Steady.bind opens
            (Steady.bind (fixed_members here.2 props) (Steady.bind payload (.pure _))))
        | some s => exact Steady.bind (Steady.map (up s rfl) some) (Steady.bind opens
            (Steady.bind (fixed_members here.2 props) (Steady.bind payload (.pure _))))

/-! The token check. -/

/-- How the check describes a supplied level. -/
def described : ScopeCtx → String
  | .mk p ps op pr out bs act id =>
      reprStr (ScopeCtx.mk none ps op pr out bs act id) ++ "^" ++ reprStr (ScopeCtx.hostChainOf p)

/-- Nothing is misplaced, and each token has the description that `D` gives. -/
structure Calm (D : Nat → String) (s : HostProvenanceScan) : Prop where
  placed : s.misplaced = false
  single : s.conflict = none
  known : ∀ e ∈ s.levels, e.2 = D e.1

def Keeps (D : Nat → String) (c : StateM HostProvenanceScan Unit) : Prop :=
  ∀ s, Calm D s → Calm D (c.run s).2

theorem Keeps.pure {D : Nat → String} : Keeps D (Pure.pure ()) := fun _ h => h

theorem Keeps.bind {D : Nat → String} {c : StateM HostProvenanceScan Unit}
    {f : Unit → StateM HostProvenanceScan Unit} (h : Keeps D c) (h' : Keeps D (f ())) :
    Keeps D (c >>= f) :=
  fun s calm => h' _ (h s calm)

theorem Keeps.each {α : Type} {D : Nat → String} {f : α → StateM HostProvenanceScan Unit}
    {xs : List α} (h : ∀ x ∈ xs, Keeps D (f x)) : Keeps D (xs.forM f) := by
  induction xs with
  | nil => exact .pure
  | cons x xs ih =>
    exact (h x List.mem_cons_self).bind (ih fun y mem => h y (List.mem_cons_of_mem _ mem))

theorem Keeps.attached {α : Type} {D : Nat → String} {xs : List α}
    {f : {x // x ∈ xs} → StateM HostProvenanceScan Unit} (h : ∀ x mem, Keeps D (f ⟨x,mem⟩)) :
    Keeps D (xs.attach.forM f) :=
  .each fun x _ => h x.1 x.2

def Scanned (D : Nat → String) : Item → Prop
  | .expr e => Keeps D (scanHostProvenanceExpr e)
  | .rows es => ∀ e ∈ es, Keeps D (scanHostProvenanceExpr e)
  | .body a => Keeps D (scanHostProvenanceAlgorithm a)
  | .level s => Keeps D (scanHostProvenanceScope s)
  | .leaf => True

theorem level_kept {D : Nat → String} {p : Option ScopeCtx} {ps : List Ident} {op : List Expr}
    {pr : List PropDef} {q : Nat}
    (eq : described (.mk p ps op pr [] [] none (some (.host q))) = D q) :
    Keeps D (modify (HostProvenanceScan.level (.mk p ps op pr [] [] none (some (.host q))) q)) := by
  intro s calm
  have run : ((modify (HostProvenanceScan.level (.mk p ps op pr [] [] none (some (.host q))) q) :
      StateM HostProvenanceScan Unit).run s).2 =
        HostProvenanceScan.level (.mk p ps op pr [] [] none (some (.host q))) q s := rfl
  rw [run]
  obtain ⟨levels,misplaced,conflict⟩ := s
  obtain ⟨rfl,rfl,known⟩ := calm
  rw [HostProvenanceScan.level]
  simp only [described] at eq
  simp only [eq]
  cases hit : levels.find? (·.1 == q) with
  | none =>
    refine ⟨rfl,rfl,?_⟩
    intro e mem
    rcases List.mem_cons.mp mem with rfl|mem
    · rfl
    · exact known e mem
  | some e =>
    obtain ⟨t,x⟩ := e
    have same : x = D q := by
      have := known _ (List.mem_of_find?_eq_some hit)
      have at' : t = q := by simpa using List.find?_some hit
      rw [←at']
      exact this
    simp only [same,beq_self_eq_true,ite_true]
    exact ⟨rfl,rfl,known⟩

/-- A supplied level has the description of its token. -/
def Told (D : Nat → String) : Item → Prop
  | .level s => ∀ q, s.declarationId = some (.host q) → described s = D q
  | _ => True

theorem Keeps.member {D : Nat → String} {p : PropDef} (mark : Stamped p.identity)
    (h : Keeps D (scanHostProvenanceAlgorithm p.alg)) : Keeps D (scanHostProvenanceProperty p) := by
  obtain ⟨n,eq⟩ := mark
  rw [scanHostProvenanceProperty,eq]
  exact h

theorem scanned {D : Nat → String} (x : Item) :
    (∀ y ∈ places x, Prepared y ∧ Told D y) → Scanned D x := by
  induction x using grow with
  | step x ih =>
    intro all
    have h : ∀ y ∈ parts x, Scanned D y := fun y mem =>
      ih y mem fun z there => all z (places_part mem there)
    have here := all x (places_self x)
    clear ih all
    cases x with
    | leaf => trivial
    | rows es => exact rows_parts h
    | expr e =>
      have h := expr_parts h
      rw [Scanned,scanHostProvenanceExpr.eq_def]
      cases e with
      | param | num | stringLiteral | boolLiteral | resolve | emptySequence => exact .pure
      | unary o e | sequenceSpread e | algorithmExpr e => exact h _ List.mem_cons_self
      | listLiteral es | capture es =>
        exact .attached fun e mem => h (.rows es) List.mem_cons_self e mem
      | binary o a b => exact Keeps.bind (h (.expr a) (by simp [terms])) (h (.expr b) (by simp [terms]))
      | comparison e ls =>
        exact Keeps.bind (h (.expr e) (by simp [terms])) (.attached fun l mem =>
          h (.expr l.operand) (by simp only [terms,List.mem_cons,List.mem_map]; exact .inr ⟨l,mem,rfl⟩))
      | index e es | call e es =>
        exact Keeps.bind (h (.expr e) (by simp [terms]))
          (.attached fun x mem => h (.rows es) (by simp [terms]) x mem)
      | dotMember t n f args =>
        refine Keeps.bind (h (.expr t) (by simp [terms])) (Keeps.bind (h (.expr f) (by simp [terms])) ?_)
        cases args with
        | none => exact .pure
        | some es => exact .attached fun x mem => h (.rows es) (by simp [terms]) x mem
    | level s =>
      obtain ⟨opens,props,up⟩ := level_parts h
      obtain ⟨p,ps,op,pr,out,bs,act,id⟩ := s
      obtain ⟨⟨rfl,rfl,rfl,⟨q,rfl⟩,marks⟩,told⟩ := here
      rw [Scanned,scanHostProvenanceScope.eq_def]
      refine Keeps.bind (level_kept (told q rfl)) ?_
      have tail : Keeps D (do
          op.attach.forM fun ⟨e,_⟩ => scanHostProvenanceExpr e
          pr.attach.forM fun ⟨p,_⟩ => scanHostProvenanceProperty p
          ([] : List Expr).attach.forM fun ⟨e,_⟩ => scanHostProvenanceExpr e
          ([] : List CondBranch).attach.forM fun ⟨b,_⟩ => scanHostProvenanceAlgorithm b.body) :=
        Keeps.bind (.attached fun e mem => opens e mem)
          (Keeps.bind (.attached fun p mem => .member (marks p mem) (props p mem))
            (Keeps.bind .pure .pure))
      cases p with
      | none => exact tail
      | some s => exact Keeps.bind (up s rfl) tail
    | body a =>
      obtain ⟨opens,props,up,payload⟩ := body_parts h
      rw [Scanned,scanHostProvenanceAlgorithm.eq_def]
      cases a with
      | builtin b => exact .pure
      | mk p ps op pr out id =>
        obtain ⟨⟨⟨n,rfl⟩,marks⟩,_⟩ := here
        have tail : Keeps D (do
            op.attach.forM fun ⟨e,_⟩ => scanHostProvenanceExpr e
            pr.attach.forM fun ⟨p,_⟩ => scanHostProvenanceProperty p
            out.attach.forM fun ⟨e,_⟩ => scanHostProvenanceExpr e) :=
          Keeps.bind (.attached fun e mem => opens e mem)
            (Keeps.bind (.attached fun p mem => .member (marks p mem) (props p mem))
              (.attached fun e mem => payload e mem))
        cases p with
        | none => exact tail
        | some s => exact Keeps.bind (up s rfl) tail
      | conditional p op bs id =>
        obtain ⟨⟨⟨n,rfl⟩,marks⟩,_⟩ := here
        have tail : Keeps D (do
            op.attach.forM fun ⟨e,_⟩ => scanHostProvenanceExpr e
            bs.attach.forM fun ⟨b,_⟩ => scanHostProvenanceAlgorithm b.body) :=
          Keeps.bind (.attached fun e mem => opens e mem) (.attached fun b mem => payload b mem)
        cases p with
        | none => exact tail
        | some s => exact Keeps.bind (up s rfl) tail
      | «alias» p op pr e id r =>
        obtain ⟨⟨⟨n,rfl⟩,marks⟩,_⟩ := here
        have tail : Keeps D (do
            op.attach.forM fun ⟨e,_⟩ => scanHostProvenanceExpr e
            pr.attach.forM fun ⟨p,_⟩ => scanHostProvenanceProperty p
            scanHostProvenanceExpr e) :=
          Keeps.bind (.attached fun e mem => opens e mem)
            (Keeps.bind (.attached fun p mem => .member (marks p mem) (props p mem)) payload)
        cases p with
        | none => exact tail
        | some s => exact Keeps.bind (up s rfl) tail

/-! The three checks of a prepared program. -/

theorem incoming_ok {e : Expr} (h : ∀ y ∈ places (.expr e), Prepared y) :
    checkIncomingProgram e = .ok () := by
  have : e.holdsActivatedHostLevel = false := inactive (.expr e) h
  rw [checkIncomingProgram,this]
  rfl

theorem identified_same {e : Expr} (h : ∀ y ∈ places (.expr e), Prepared y) :
    (identifyPropertyExpr e).run' 0 = e := fixed (.expr e) h 0

theorem tokens_ok {D : Nat → String} {e : Expr}
    (h : ∀ y ∈ places (.expr e), Prepared y ∧ Told D y) : hostTokenViolation? e = none := by
  have calm := scanned (.expr e) h {} ⟨rfl,rfl,by simp⟩
  rw [hostTokenViolation?]
  simp only [calm.placed,calm.single]
  rfl

end RustM4.CoreTree
