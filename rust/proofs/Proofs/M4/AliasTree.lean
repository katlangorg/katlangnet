import Proofs.M4.AliasFuel
import Proofs.M4.CoreTree

/-! The alias count of a canonical tree is enough fuel for its alias chase.
A chase steps from one algorithm of the tree to another one, and it never
leaves the tree. -/

namespace RustM4.CoreTree

open KatLang
open AliasFuel (Spot linked hop stands)

/-- The callable aliases at and below a place. -/
def count : Item → Nat
  | .expr e => e.aliasCount
  | .rows es => (es.map Expr.aliasCount).sum
  | .body a => a.aliasCount
  | .level s => ScopeCtx.parentAliasCount (some s)
  | .leaf => 0

def alone : Item → Nat
  | .body a => if linked a then 1 else 0
  | _ => 0

theorem count_expr (e : Expr) : count (.expr e) = e.aliasCount := rfl
theorem count_rows (es : List Expr) : count (.rows es) = (es.map Expr.aliasCount).sum := rfl
theorem count_body (a : Algorithm) : count (.body a) = a.aliasCount := rfl
theorem count_level (s : ScopeCtx) : count (.level s) = ScopeCtx.parentAliasCount (some s) := rfl
theorem count_leaf : count .leaf = 0 := rfl

theorem count_above (s : Option ScopeCtx) :
    ((above s).map fun y => count y.item).sum = ScopeCtx.parentAliasCount s := by
  cases s with
  | none =>
    rw [ScopeCtx.parentAliasCount.eq_def]
    rfl
  | some s => simp [above,count_level]

theorem count_members (c : List Algorithm) (ps : List PropDef) :
    ((members c ps).map fun y => count y.item).sum = (ps.map fun p => p.alg.aliasCount).sum := by
  rw [members,List.map_map]
  rfl

theorem count_arms (bs : List CondBranch) (c : List Algorithm) (t : Ident) :
    ((bs.flatMap fun b => [(⟨.leaf,c,t⟩ : Job),⟨.body b.body,c,t⟩]).map fun y => count y.item).sum =
      (bs.map fun b => b.body.aliasCount).sum := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih]
    simp [count_leaf,count_body]

theorem count_eq (j : Job) :
    count j.item = alone j.item + ((below j).map fun y => count y.item).sum := by
  obtain ⟨it,c,t⟩ := j
  cases it with
  | leaf => rfl
  | rows es =>
    simp only [count_rows,alone,below,List.map_map,Nat.zero_add]
    rfl
  | expr e =>
    simp only [count_expr,alone,below,List.map_map,Nat.zero_add]
    rw [Expr.aliasCount.eq_def]
    cases e with
    | dotMember e m f args => cases args <;> simp [terms,count_expr,count_rows,Nat.add_assoc]
    | comparison e ls =>
      simp only [terms,List.map_cons,List.sum_cons,List.map_map]
      rfl
    | _ => simp [terms,count_expr,count_rows,count_body]
  | level s =>
    obtain ⟨p,ps,op,pr,out,bs,act,id⟩ := s
    simp only [count_level,alone,below,List.map_cons,List.map_append,List.sum_cons,List.sum_append,
      count_members,count_above,count_rows,ScopeCtx.opens,ScopeCtx.props,
      ScopeCtx.parent,Nat.zero_add]
    rw [ScopeCtx.parentAliasCount.eq_def]
    dsimp only
    omega
  | body a =>
    simp only [count_body,below,List.map_cons,List.map_append,List.sum_cons,List.sum_append,
      count_members,count_above,count_rows]
    rw [Algorithm.aliasCount.eq_def]
    cases a with
    | mk p ps op pr out id =>
      simp only [alone,linked,payload,Algorithm.opens,Algorithm.props,Algorithm.parent,count_rows,
        count_leaf,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Bool.false_eq_true,
        ite_false]
      omega
    | builtin b =>
      simp [alone,linked,payload,Algorithm.opens,Algorithm.props,Algorithm.parent,count_rows,
        count_leaf,ScopeCtx.parentAliasCount]
    | conditional p op bs id =>
      simp only [alone,linked,payload,Algorithm.opens,Algorithm.props,Algorithm.parent,count_arms,
        List.map_nil,List.sum_nil,Bool.false_eq_true,ite_false]
      omega
    | «alias» p op pr e id r =>
      simp only [alone,linked,payload,Algorithm.opens,Algorithm.props,Algorithm.parent,count_expr,
        List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,ite_true]
      omega

/-- An algorithm of the tree with its enclosing declarations. -/
def spot (j : Job) : Option Spot :=
  match j.item with
  | .body a => some (outer a j.chain,a)
  | _ => none

def spots (r : Job) : List Spot := (jobs r).filterMap spot

theorem mem_spots {r j : Job} {a : Algorithm} (mem : j ∈ jobs r) (eq : j.item = .body a) :
    (outer a j.chain,a) ∈ spots r :=
  List.mem_filterMap.mpr ⟨j,mem,by simp [spot,eq]⟩

theorem spots_mem {r : Job} {x : Spot} (h : x ∈ spots r) :
    ∃ j ∈ jobs r, j.item = .body x.2 ∧ outer x.2 j.chain = x.1 := by
  obtain ⟨j,mem,eq⟩ := List.mem_filterMap.mp h
  refine ⟨j,mem,?_⟩
  unfold spot at eq
  split at eq
  · next a item => cases eq; exact ⟨item,rfl⟩
  · cases eq

theorem spots_count (r : Job) : (spots r).countP (fun y => linked y.2) = count r.item := by
  induction r using climb with
  | step r ih =>
    have own : ([r].filterMap spot).countP (fun y => linked y.2) = alone r.item := by
      obtain ⟨it,c,t⟩ := r
      cases it with
      | body a => cases linked' : linked a <;> simp [spot,alone,linked']
      | _ => rfl
    have rest (js : List Job) (each : ∀ y ∈ js,
        (spots y).countP (fun z => linked z.2) = count y.item) :
        ((js.flatMap jobs).filterMap spot).countP (fun y => linked y.2) =
          (js.map fun y => count y.item).sum := by
      induction js with
      | nil => rfl
      | cons y js jh =>
        rw [List.flatMap_cons,List.filterMap_append,List.countP_append,List.map_cons,List.sum_cons,
          jh fun z m => each z (List.mem_cons_of_mem _ m)]
        congr 1
        exact each y List.mem_cons_self
    rw [spots,jobs_eq,←List.singleton_append,List.filterMap_append,List.countP_append,own,
      rest _ ih,←count_eq]

/-- Everything in the tree is reached step by step. -/
theorem jobs_induct {r : Job} {P : Job → Prop} (root : P r)
    (step : ∀ j ∈ jobs r, P j → ∀ y ∈ below j, P y) : ∀ j ∈ jobs r, P j := by
  have all (x : Job) : x ∈ jobs r → P x → ∀ j ∈ jobs x, P j := by
    induction x using climb with
    | step x ih =>
      intro mem holds j there
      rw [jobs_eq] at there
      rcases List.mem_cons.mp there with rfl|there
      · exact holds
      · obtain ⟨y,under,there⟩ := List.mem_flatMap.mp there
        exact ih y under (jobs_below mem under) (step x mem holds y under) j there
  exact all r (jobs_self r) root

/-- What the declarations of a chain offer belongs to the tree. -/
def Good (r : Job) (c : List Algorithm) : Prop :=
  ∀ pre o post, c = pre ++ o :: post → ∀ p ∈ o.props, (outer p.alg (pre ++ [o]),p.alg) ∈ spots r

theorem good_nil (r : Job) : Good r [] := by
  intro pre o post eq
  exact (List.append_ne_nil_of_right_ne_nil pre (List.cons_ne_nil o post) eq.symm).elim

theorem good_last {r : Job} {c : List Algorithm} {a : Algorithm} (good : Good r c)
    (own : ∀ p ∈ a.props, (outer p.alg (c ++ [a]),p.alg) ∈ spots r) : Good r (c ++ [a]) := by
  intro pre o post eq p mem
  rcases List.eq_nil_or_concat post with rfl|⟨post',z,rfl⟩
  · obtain ⟨rfl,last⟩ := List.append_inj' eq rfl
    cases last
    exact own p mem
  · rw [List.concat_eq_append,←List.cons_append,←List.append_assoc] at eq
    obtain ⟨eq,_⟩ := List.append_inj' eq rfl
    exact good pre o post' eq p mem

theorem good_outer {r : Job} {c : List Algorithm} (good : Good r c) (a : Algorithm) :
    Good r (outer a c) := by
  unfold outer
  split
  · exact good_nil r
  · exact good

theorem member_spot {r j : Job} {a : Algorithm} (mem : j ∈ jobs r) (eq : j.item = .body a)
    {p : PropDef} (h : p ∈ a.props) : (outer p.alg (inner a j.chain),p.alg) ∈ spots r := by
  have down : (⟨.body p.alg,inner a j.chain,p.name⟩ : Job) ∈ below j := by
    simp only [below,eq]
    refine List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ ?_))
    exact List.mem_map.mpr ⟨p,h,rfl⟩
  exact mem_spots (jobs_below mem down) rfl

theorem good_level {r : Job} (s : ScopeCtx) {c : List Algorithm} {t : Ident}
    (mem : (⟨.level s,c,t⟩ : Job) ∈ jobs r) : Good r s.staticChain := by
  generalize size : sizeOf s = k
  induction k using Nat.strongRecOn generalizing s c t with
  | ind k ih =>
  obtain ⟨p,ps,op,pr,out,bs,act,id⟩ := s
  have own : ∀ q ∈ pr, (outer q.alg (ScopeCtx.mk p ps op pr out bs act id).staticChain,q.alg) ∈
      spots r := by
    intro q h
    have down : (⟨.body q.alg,(ScopeCtx.mk p ps op pr out bs act id).staticChain,q.name⟩ : Job) ∈
        below ⟨.level (.mk p ps op pr out bs act id),c,t⟩ := by
      simp only [below,ScopeCtx.props]
      refine List.mem_cons_of_mem _ (List.mem_append_left _ ?_)
      exact List.mem_map.mpr ⟨q,h,rfl⟩
    exact mem_spots (jobs_below mem down) rfl
  cases p with
  | none =>
    rw [ScopeCtx.staticChain] at own ⊢
    exact good_last (good_nil r) own
  | some s' =>
    have less : sizeOf s' < k := by
      rw [←size,ScopeCtx.mk.sizeOf_spec,Option.some.sizeOf_spec]
      omega
    have up := ih _ less s' (c := []) (t := plain) (jobs_below mem (by
      simp only [below,ScopeCtx.parent]
      refine List.mem_cons_of_mem _ (List.mem_append_right _ ?_)
      simp [above])) rfl
    rw [ScopeCtx.staticChain] at own ⊢
    exact good_last up own

theorem good_all {r : Job} (start : Good r r.chain) : ∀ j ∈ jobs r, Good r j.chain := by
  refine jobs_induct start ?_
  rintro ⟨it,c,t⟩ mem good y under
  have up {s : Option ScopeCtx} {y : Job} (h : y ∈ above s) : Good r y.chain := by
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    exact good_nil r
  cases it with
  | leaf => cases under
  | expr e =>
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp under
    exact good
  | rows es =>
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp under
    exact good
  | level s =>
    have here := good_level s mem
    simp only [below,members,List.mem_cons,List.mem_append,List.mem_map] at under
    rcases under with rfl|⟨_,_,rfl⟩|under
    · exact here
    · exact here
    · exact up under
  | body a =>
    have here : Good r (inner a c) :=
      good_last (good_outer good a) fun p h => member_spot mem rfl h
    have pay : ∀ y ∈ payload a (inner a c) t, y.chain = inner a c := by
      intro y h
      cases a <;> simp only [payload,List.mem_cons,List.mem_flatMap,List.not_mem_nil,
        or_false] at h
      · rcases h with rfl|rfl <;> rfl
      · rcases h with rfl|rfl <;> rfl
      · obtain ⟨_,_,rfl|rfl⟩ := h <;> rfl
      · subst h; rfl
    simp only [below,List.mem_cons,List.mem_append] at under
    rcases under with rfl|(under|under)|under
    · exact here
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp under
      exact here
    · rw [pay y under]
      exact here
    · exact up under

theorem lookup_mem {ps : List PropDef} {n : Ident} {p : PropDef}
    (h : lookupPropDefAny? ps n = some p) : p ∈ ps := List.mem_of_find?_eq_some h

theorem lexical_spot {r : Job} {c : List Algorithm} (good : Good r c) {n : Ident} {b : Algorithm}
    {d : List Algorithm} (h : staticLexicalLookup? c n = some (b,d)) : (outer b d,b) ∈ spots r := by
  have go : ∀ (xs : List Algorithm) (post : List Algorithm), c = xs.reverse ++ post →
      staticLexicalLookup?.go n xs = some (b,d) → (outer b d,b) ∈ spots r := by
    intro xs
    induction xs with
    | nil => intro _ _ h; cases h
    | cons o xs ih =>
      intro post eq h
      rw [staticLexicalLookup?.go] at h
      cases hit : Algorithm.lookupPropDefAny? o n with
      | none =>
        rw [hit] at h
        exact ih (o::post) (by rw [eq]; simp) h
      | some p =>
        rw [hit] at h
        cases h
        have := good xs.reverse o post (by rw [eq]; simp) p (lookup_mem hit)
        simpa using this
  exact go c.reverse [] (by simp) h

/-- The head of a member path and its names from the head outwards. -/
inductive Spined : Expr → Expr → List Ident → Prop where
  | stop {e} : (∀ r m f, e ≠ .dotMember r m f none) → Spined e e []
  | dot {e m f h ns} : Spined e h ns → Spined (.dotMember e m f none) h (ns ++ [m])

theorem spined_total (e : Expr) : ∃ h ns, Spined e h ns := by
  generalize size : sizeOf e = k
  induction k using Nat.strongRecOn generalizing e with
  | ind k ih =>
  by_cases path : ∃ r m f, e = .dotMember r m f none
  · obtain ⟨r,m,f,rfl⟩ := path
    obtain ⟨h,ns,rest⟩ := ih _ (by rw [←size,Expr.dotMember.sizeOf_spec]; omega) r rfl
    exact ⟨h,ns ++ [m],.dot rest⟩
  · exact ⟨e,[],.stop fun r m f eq => path ⟨r,m,f,eq⟩⟩

theorem spined_nil {e h : Expr} {ns : List Ident} (path : Spined e h ns) (bare : ns = []) :
    h = e := by
  cases path with
  | stop => rfl
  | dot => exact (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _) bare).elim

/-- Only a name or the receiver of a member path starts a static path. -/
def began (h : Expr) (ns : List Ident) : Option (Expr × List Ident) :=
  match h with
  | .resolve _ => some (h,ns)
  | .algorithmExpr _ => if ns.isEmpty then none else some (h,ns)
  | _ => none

theorem path_dot (e : Expr) (m : Ident) (f : Expr) :
    Expr.staticAliasPath? (.dotMember e m f none) = match e with
      | .algorithmExpr b => some (.algorithmExpr b,[m])
      | _ => (Expr.staticAliasPath? e).map fun x => (x.1,x.2 ++ [m]) := by
  cases e <;> rw [Expr.staticAliasPath?.eq_def]

theorem spined_path {e h : Expr} {ns : List Ident} (path : Spined e h ns) :
    Expr.staticAliasPath? e = began h ns := by
  induction path with
  | @stop e stuck =>
    cases e with
    | dotMember r m f args =>
      cases args with
      | none => exact (stuck r m f rfl).elim
      | some args => rfl
    | _ => rfl
  | @dot e m f h ns path ih =>
    rw [path_dot]
    cases e with
    | algorithmExpr b =>
      cases path with
      | stop => simp [began]
    | _ =>
      rw [ih]
      cases h with
      | algorithmExpr b =>
        cases ns with
        | nil => cases spined_nil path rfl
        | cons n ns => simp [began]
      | _ => simp [began]

theorem spined_job {r : Job} {e h : Expr} {ns : List Ident} (path : Spined e h ns) :
    ∀ {c t}, (⟨.expr e,c,t⟩ : Job) ∈ jobs r → ∃ t', (⟨.expr h,c,t'⟩ : Job) ∈ jobs r := by
  induction path with
  | stop => exact fun mem => ⟨_,mem⟩
  | dot _ ih =>
    intro c t mem
    exact ih (jobs_below mem (y := ⟨.expr _,c,plain⟩) (by simp [below,terms]))

theorem path_spot {r : Job} {e : Expr} {c : List Algorithm} {t : Ident}
    (mem : (⟨.expr e,c,t⟩ : Job) ∈ jobs r) {b : Algorithm} {ns : List Ident}
    (h : Expr.staticAliasPath? e = some (.algorithmExpr b,ns)) : (outer b c,b) ∈ spots r := by
  obtain ⟨x,xs,path⟩ := spined_total e
  rw [spined_path path] at h
  have head : x = .algorithmExpr b := by
    unfold began at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h; rfl
    · cases h
  subst head
  obtain ⟨t',there⟩ := spined_job path mem
  exact mem_spots (jobs_below there (y := ⟨.body b,c,plain⟩) (by simp [below,terms])) rfl

theorem steps_spot {r : Job} (ns : List Ident) {x : Option (Algorithm × List Algorithm)}
    (start : ∀ b d, x = some (b,d) → (outer b d,b) ∈ spots r) {b : Algorithm} {d : List Algorithm}
    (h : ns.foldl (fun acc step => acc.bind fun (value,valueChain) =>
      (Algorithm.lookupPropDefAny? value step).map fun prop =>
        (prop.alg,(if value.isModuleRoot then [] else valueChain) ++ [value])) x = some (b,d)) :
    (outer b d,b) ∈ spots r := by
  induction ns generalizing x with
  | nil => exact start b d h
  | cons n ns ih =>
    refine ih ?_ h
    intro b' d' eq
    obtain ⟨⟨v,vc⟩,from',eq⟩ := Option.bind_eq_some_iff.mp eq
    obtain ⟨p,hit,eq⟩ := Option.map_eq_some_iff.mp eq
    cases eq
    obtain ⟨j,mem,item,chain⟩ := spots_mem (start v vc from')
    have := member_spot mem item (lookup_mem hit)
    rw [inner,chain] at this
    exact this

/-- A chase step stays in the tree. -/
theorem closed {r : Job} (start : Good r r.chain) :
    ∀ x ∈ spots r, ∀ y, hop x = some y → y ∈ spots r := by
  intro x mem y h
  obtain ⟨j,there,item,chain⟩ := spots_mem mem
  obtain ⟨c,a⟩ := x
  simp only at item chain
  subst chain
  cases a with
  | «alias» p op pr e id rf =>
    rw [hop] at h
    obtain ⟨⟨b,d⟩,step,rfl⟩ := Option.map_eq_some_iff.mp h
    have here : Good r (inner (.alias p op pr e id rf) j.chain) :=
      good_last (good_outer (good_all start j there) _) fun p h => member_spot there item h
    have row : (⟨.expr e,inner (.alias p op pr e id rf) j.chain,j.title⟩ : Job) ∈ jobs r := by
      refine jobs_below there ?_
      simp only [below,item,payload]
      simp
    simp only [staticAliasStep?] at step
    split at step
    · cases step
    · next hd ns path =>
      obtain ⟨⟨b',d'⟩,last,eq⟩ := Option.map_eq_some_iff.mp step
      cases eq
      refine steps_spot ns ?_ last
      intro v vc from'
      split at from'
      · exact lexical_spot here from'
      · cases from'
        exact path_spot row path
      · cases from'
  | _ => cases h

/-- The alias count of the tree decides every chase in it. -/
theorem fuel {r j : Job} (start : Good r r.chain) (mem : j ∈ jobs r) {a : Algorithm}
    (item : j.item = .body a) :
    staticAliasCycle (count r.item) (outer a j.chain) a = true ↔
      ∀ m, stands m (outer a j.chain,a) = true := by
  rw [AliasFuel.decides (closed start) (mem_spots mem item) (le_of_eq (spots_count r))]
  exact forall_congr' fun m => by rw [AliasFuel.cycle_stands]

end RustM4.CoreTree
