import Proofs.M4.HostTwins

/-! Every submission in the domain of the canonical model has a canonical
program. An algorithm and a supplied level are read after the parts below
them, so the parts can be taken in the order in which they finish. -/

namespace RustM4.HostTree

open Aeneas.Std katlang_kernel
open KatLang (Algorithm Expr PropDef CondBranch ScopeCtx Ident)
open Structural ParentGraph Admit.Walk

variable {g : graph.Graph} {acc : List host.Access} {word : graph.Name → String}
  {d : Network} {root : preflight.Part} {count : Nat}

/-- What the construction reads of a submission that passed the first
checks. -/
structure Soil (g : graph.Graph) (acc : List host.Access) (word : graph.Name → String)
    (count : Nat) : Prop where
  sound : Host.Shape.Sound false g
  empty : g.rows.val[0]?.map (·.val) = some []
  levels : Host.Encoding g.levels.val
  letters : Lettered g word
  terms : ∀ v ∈ g.nodes.val, Host.Bounds.Term g count v.term
  patterns : ∀ ps ∈ g.patterns.val, ∀ p ∈ ps.val, Host.Bounds.Pattern g p
  members : ∀ p ∈ g.members.val, p.name.val < g.names.words.val.length
  policy : ∀ x ∈ acc, Host.Bounds.Policy g.names x
  parameters : ∀ a ∈ g.bodies.val, a.parameters.val < g.patterns.val.length

theorem Soil.void (soil : Soil g acc word count) {r : graph.Rows} (zero : r = 0#usize) : Void g r := by
  obtain ⟨v,get,nothing⟩ := Option.map_eq_some_iff.mp soil.empty
  subst zero
  exact ⟨v,get,nothing⟩

theorem Soil.ready (soil : Soil g acc word count) {p : graph.Pattern}
    (mem : ∃ ps ∈ g.patterns.val, p ∈ ps.val) : Ready g word p := by
  obtain ⟨ps,row,here⟩ := mem
  have kind := (soil.patterns ps row p here).1
  refine ⟨fun b eq => ⟨soil.sound.full ps row p here b eq,soil.letters _ ?_⟩,
    fun n eq => soil.letters _ ?_⟩
  · rw [eq] at kind; exact kind
  · rw [eq] at kind; exact kind

theorem Soil.known (soil : Soil g acc word count) (m : Nat) : Known g word acc[m]? := by
  cases get : acc[m]? with
  | none => trivial
  | some x =>
    have ok := soil.policy x (List.mem_of_getElem? get)
    cases x with
    | Captured ns rs =>
      obtain ⟨one,two⟩ := ok
      exact ⟨fun n mem => soil.letters n (one n mem),
        fun v eq r mem => soil.letters _ (two v eq r mem)⟩
    | Exported | Conditional => trivial

theorem members_grow (soil : Soil g acc word count) {ids : List graph.Member} {ms : List Arc}
    (props : List.Forall₂ (memberEdge g) ids ms) (below : ∀ e ∈ ms, Grows g acc word e.part) :
    ∃ ds, View g acc word (.members ids) (.members ds) := by
  induction props with
  | nil => exact ⟨[],.members_nil⟩
  | @cons m e ids ms edge _ ih =>
    obtain ⟨ds,rest⟩ := ih fun x mem => below x (List.mem_cons_of_mem _ mem)
    obtain ⟨p,a,get,_,rfl⟩ := edge
    obtain ⟨b,view⟩ := (below _ List.mem_cons_self).body
    exact ⟨_,.members_cons get (soil.letters _ (soil.members p (List.mem_of_getElem? get)))
      (soil.known _) view rest⟩

theorem arms_grow {xs : List graph.Arm} (below : ∀ x ∈ xs, Grows g acc word (.Body x.body))
    (heads : ∀ x ∈ xs, ∃ v ps, g.patterns.val[x.patterns.val]? = some v ∧ Arguments g word v.val ps) :
    ∃ bs, View g acc word (.arms xs) (.arms bs) := by
  induction xs with
  | nil => exact ⟨[],.arms_nil⟩
  | cons x xs ih =>
    obtain ⟨bs,rest⟩ := ih (fun y mem => below y (List.mem_cons_of_mem _ mem))
      fun y mem => heads y (List.mem_cons_of_mem _ mem)
    obtain ⟨a,view⟩ := (below x List.mem_cons_self).body
    obtain ⟨v,ps,get,args⟩ := heads x List.mem_cons_self
    exact ⟨_,.arms_cons get args view rest⟩

theorem parent_grows {a : graph.Algorithm}
    (below : ∀ e ∈ parents a, Grows g acc word e.part) :
    ∃ s, View g acc word (.parent a.parent) (.parent s) := by
  cases eq : a.parent with
  | none => exact ⟨none,.root⟩
  | some q =>
    obtain ⟨s,view⟩ := (below (bare (.Level q)) (by simp [parents,eq])).level
    exact ⟨some s,view⟩

theorem body_grows (soil : Soil g acc word count) (table : Table g d) (state : Statable g d root)
    {xs : List preflight.Part} (fin : Finishes d xs) (inside : xs ⊆ d.nodes) {i : graph.Instance}
    (here : preflight.Part.Body i ∈ d.nodes) (reach : Reached d root (.Body i))
    (under : ∀ e ∈ d.children (.Body i), e.part ∈ xs) (below : ∀ p ∈ xs, Grows g acc word p) :
    Grows g acc word (.Body i) := by
  have read := table.read _ here
  generalize d.children (.Body i) = cs at read under
  cases read with
  | @body _ a ms stored props _ =>
    have mine : a ∈ g.bodies.val := List.mem_of_getElem? stored
    have form := soil.sound.bodies a mine
    have whole : Whole g i a := ⟨stored,form.local,form.live⟩
    have tree (e : Arc) (mem : e ∈ bodyEdges a ms true) : Grows g acc word e.part :=
      below _ (under e mem)
    obtain ⟨ds,members⟩ := members_grow soil props fun e mem =>
      tree e (by simp [bodyEdges,contents,mem])
    obtain ⟨os,opens⟩ := (tree (bare (.Rows a.opens false)) (by simp [bodyEdges,contents])).rows
    obtain ⟨s,up⟩ := parent_grows (a := a) fun e mem => tree e (by simp [bodyEdges,mem])
    have single {w : Bool} (kind : HostRules.signed a.kind = some w) :
        Grows g acc word (.Body i) := by
      have group : bare (.Patterns a.parameters) ∈ bodyEdges a ms true := by
        cases shape : a.kind <;> simp [HostRules.signed,shape] at kind <;>
          simp [bodyEdges,contents,payload,shape]
      have output : bare (.Rows a.output false) ∈ bodyEdges a ms true := by
        cases shape : a.kind <;> simp [HostRules.signed,shape] at kind <;>
          simp [bodyEdges,contents,payload,shape]
      obtain ⟨v,get,all⟩ := HostRules.groups table fin inside _ (under _ group)
      obtain ⟨items,unfold,within⟩ := all true
      obtain ⟨ps,list⟩ := parameters_grow unfold
        (state.lists i a w v items reach stored kind get unfold)
        fun x mem => soil.ready (within x mem)
      obtain ⟨es,rows⟩ := (tree _ output).rows
      exact ⟨_,.body (.ordinary whole kind get list opens members rows up)⟩
    have shape := form.kind
    cases kind : a.kind with
    | Inferred => exact single (by rw [kind]; rfl)
    | Written => exact single (by rw [kind]; rfl)
    | Branch => exact single (by rw [kind]; rfl)
    | Family =>
      rw [kind] at shape
      obtain ⟨zero,bald⟩ := shape
      have arc {b : graph.Arm} (there : b ∈ a.arms.val) (e : Arc)
          (one : e = bare (.Head b.patterns) ∨ e = bare (.Body b.body)) : e ∈ bodyEdges a ms true := by
        have : e ∈ arms a.arms.val :=
          List.mem_flatMap.mpr ⟨b,there,by rcases one with rfl|rfl <;> simp⟩
        simp [bodyEdges,contents,payload,kind,this]
      obtain ⟨bs,branches⟩ := arms_grow (xs := a.arms.val) (g := g) (acc := acc) (word := word)
        (fun b there => tree _ (arc there (bare (.Body b.body)) (.inr rfl)))
        fun b there => by
          have head : preflight.Part.Head b.patterns ∈ xs := under _ (arc there _ (.inl rfl))
          have read := table.read _ (inside head)
          have down := HostRules.finished_below fin _ head
          generalize d.children (.Head b.patterns) = es at read down
          cases read
          obtain ⟨v,get,all⟩ := HostRules.groups table fin inside b.patterns
            (down (bare (.Patterns b.patterns)) (by simp))
          obtain ⟨items,unfold,within⟩ := all true
          obtain ⟨ps,args⟩ := arguments_grow unfold
            (state.heads i a b v items reach stored kind there get unfold)
            fun x mem => soil.ready (within x mem)
          exact ⟨v,ps,get,args⟩
      exact ⟨_,.body (.family whole kind (bald rfl) (soil.void zero) opens branches up)⟩
    | Alias t r f =>
      obtain ⟨e,target⟩ := (tree (rowEdge t) (by simp [bodyEdges,contents,payload,kind])).expr
      exact ⟨_,.body (.alias whole kind opens members target up)⟩
    | Native c =>
      rw [kind] at shape
      obtain ⟨bald,free,first,last,_,small⟩ := shape
      exact ⟨_,.body (.native whole kind bald free (soil.void first) (soil.void last)
        ⟨_,List.getElem?_eq_getElem (soil.parameters a mine)⟩
        (List.getElem?_eq_getElem (show a.identity.val < builtins.length from small)))⟩

theorem level_grows (soil : Soil g acc word count) (table : Table g d) {xs : List preflight.Part}
    {q : graph.Parent} (here : preflight.Part.Level q ∈ d.nodes)
    (under : ∀ e ∈ d.children (.Level q), e.part ∈ xs) (below : ∀ p ∈ xs, Grows g acc word p) :
    Grows g acc word (.Level q) := by
  have read := table.read _ here
  generalize d.children (.Level q) = cs at read under
  cases read with
  | @level _ v a ms get stored props _ =>
    have form := soil.sound.bodies a (List.mem_of_getElem? stored)
    have whole : Whole g v.view a := ⟨stored,form.local,form.live⟩
    have tree (e : Arc) (mem : e ∈ levelEdges a ms true) : Grows g acc word e.part :=
      below _ (under e mem)
    obtain ⟨ds,members⟩ := members_grow soil props fun e mem =>
      tree e (by simp [levelEdges,levelContents,mem])
    obtain ⟨os,opens⟩ := (tree (bare (.Rows a.opens false)) (by simp [levelEdges,levelContents])).rows
    obtain ⟨s,up⟩ := parent_grows (a := a) fun e mem => tree e (by simp [levelEdges,mem])
    obtain ⟨b,ps,row,kind,zero,group,simple⟩ := soil.sound.views v (List.mem_of_getElem? get)
    cases Option.some.inj (stored.symm.trans row)
    obtain ⟨⟨k,same,token⟩,free⟩ := soil.levels q.val v get
    cases UScalar.eq_of_val_eq same
    obtain ⟨names,named⟩ := names_grow simple fun p mem =>
      soil.ready ⟨ps,List.mem_of_getElem? group,mem⟩
    exact ⟨_,.level (.level get token free whole kind group named (soil.void zero) opens members up)⟩

/-- Every reached part has a tree. -/
theorem all_grow (soil : Soil g acc word count) (table : Table g d) (state : Statable g d root)
    {xs : List preflight.Part} (fin : Finishes d xs)
    (inside : ∀ p ∈ xs, p ∈ d.nodes ∧ Reached d root p) : ∀ p ∈ xs, Grows g acc word p := by
  induction fin with
  | start => simp
  | @next xs p fin under ih =>
    have prev := ih fun q mem => inside q (List.mem_append_left _ mem)
    intro q mem
    rcases List.mem_append.mp mem with old|last
    · exact prev q old
    cases List.mem_singleton.mp last
    obtain ⟨here,reach⟩ := inside p (List.mem_append_right _ List.mem_cons_self)
    cases p with
    | Body i =>
      exact body_grows soil table state fin
        (fun r mem => (inside r (List.mem_append_left _ mem)).1) here reach under prev
    | Level k => exact level_grows soil table here under prev
    | Expr n =>
      have read := table.read _ here
      generalize d.children (.Expr n) = cs at read under
      cases read with
      | @expr _ v atoms get kids =>
        have mine := List.mem_of_getElem? get
        exact term_grows get (soil.sound.terms v mine) (soil.terms v mine) soil.letters
          soil.sound.links (fun x eq => state.numbers n v x reach get eq) kids
          fun e mem => prev _ (under e mem)
    | Rows r b =>
      have read := table.read _ here
      generalize d.children (.Rows r b) = cs at read under
      cases read with
      | @rows _ v _ get =>
        obtain ⟨es,view⟩ := rows_grow fun n mem =>
          prev (.Expr n) (under (rowEdge n) (List.mem_map.mpr ⟨n,mem,rfl⟩))
        exact ⟨_,.rows (.bundle get view)⟩
    | Head => exact ⟨_,.head⟩
    | Patterns => exact ⟨_,.patterns⟩

/-- One choice of a text for every stored name. -/
theorem letters_exist
    (names : ∀ n : graph.Name, n.val < g.names.words.val.length → ∃ s, Heads.readsText g n s) :
    ∃ word, Lettered g word := by
  have all (n : graph.Name) : ∃ s, n.val < g.names.words.val.length → Heads.readsText g n s := by
    by_cases lt : n.val < g.names.words.val.length
    · obtain ⟨s,h⟩ := names n lt
      exact ⟨s,fun _ => h⟩
    · exact ⟨"",fun h => (lt h).elim⟩
  obtain ⟨word,h⟩ := Classical.axiomOfChoice all
  exact ⟨word,h⟩

/-- The canonical naming functions give each alias target its diagnostic labels. -/
theorem labels_exist (word : graph.Name → String) :
    ∃ l : Admit.Labels, l.word = word ∧ Renders g acc l := by
  have pick (f : Expr → String) : ∃ t : graph.Node → String,
      ∀ n e, View g acc word (.node n) (.expr e) → t n = f e := by
    have all (n : graph.Node) : ∃ s : String,
        ∀ e, View g acc word (.node n) (.expr e) → s = f e := by
      by_cases has : ∃ e, View g acc word (.node n) (.expr e)
      · obtain ⟨e,view⟩ := has
        refine ⟨f e,fun e' view' => ?_⟩
        cases view_one view view'
        rfl
      · exact ⟨"",fun e view => (has ⟨e,view⟩).elim⟩
    obtain ⟨t,h⟩ := Classical.axiomOfChoice all
    exact ⟨t,h⟩
  obtain ⟨target,one⟩ := pick KatLang.openExprName
  obtain ⟨brief,two⟩ := pick KatLang.aliasDeclarationTargetName
  exact ⟨⟨word,target,brief⟩,rfl,one,two⟩

/-- The canonical program of a submission. -/
theorem image_grows (soil : Soil g acc word count) (table : Table g d) {e : host.Entry}
    (here : Admit.start e ∈ d.nodes) (state : Statable g d (Admit.start e))
    {xs ys : List preflight.Part} (fin : Finishes d xs) (tour : Tour d [] [Admit.start e] ys)
    (same : ys.Perm xs) : ∃ l stage, Image g acc l e stage := by
  have root : Grows g acc word (Admit.start e) :=
    all_grow soil table state fin (fun p mem =>
      have reach := (tour.exact p).mp (same.mem_iff.mpr mem)
      ⟨arrived table here reach,reach⟩) _ (same.mem_iff.mp ((tour.exact _).mpr .here))
  obtain ⟨l,rfl,labels⟩ := labels_exist (g := g) (acc := acc) word
  cases e with
  | Expression n =>
    obtain ⟨x,view⟩ := root.expr
    exact ⟨l,_,.expression view,labels⟩
  | Algorithm i =>
    obtain ⟨x,view⟩ := root.body
    exact ⟨l,_,.algorithm view,labels⟩

end RustM4.HostTree
