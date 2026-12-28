import Proofs.M4.TreeHeads
import Proofs.M4.AliasTree
import Proofs.M4.HostField

/-! A stored alias chain and the canonical chase of the tree that the
graph stands for. The stored context lists only the bodies that can take
part in a chain. The canonical chain lists all of them, and the bodies
left out declare none of the names that a chain looks for. -/

namespace RustM4.HostTree

open Aeneas.Std katlang_kernel
open KatLang (Algorithm Expr PropDef Ident)
open HostRules (Path Place Spine Denotes Chain Leads declared lexical origin follow outside inside)
open AliasFuel (Spot linked hop stands)
open CoreTree (Spined began)

variable {g : graph.Graph} {acc : List host.Access} {word : graph.Name → String}
  {keep : graph.Instance → Bool} {S : graph.Instance → Prop}

/-- A stored body and a canonical algorithm declare the same names. -/
def Shown (g : graph.Graph) (acc : List host.Access) (word : graph.Name → String)
    (i : graph.Instance) (o : Algorithm) : Prop :=
  ∃ a, HostRules.body g i = some a ∧ a.pending = false ∧ a.module = none ∧
    View g acc word (.members a.properties.val) (.members o.props)

/-- The declarations around a place. The path leaves some of them out. -/
def Linked (g : graph.Graph) (acc : List host.Access) (word : graph.Name → String)
    (keep : graph.Instance → Bool) (S : graph.Instance → Prop) (p : Path) (c : List Algorithm) :
    Prop :=
  ∃ js : List graph.Instance, p = js.filter keep ∧
    List.Forall₂ (Shown g acc word) js c.reverse ∧ ∀ i ∈ js, S i

/-- The bodies of a submission as far as an alias chain can see them. -/
structure Stock (g : graph.Graph) (keep : graph.Instance → Bool) (S : graph.Instance → Prop) :
    Prop where
  names : Words.Identifies g.names
  member : ∀ {i n j}, S i → declared g i n = some j → S j
  block : ∀ {i t h ns e j}, S i → HostRules.target g i = some t → Spine g t h ns →
    g.nodes.val[h.val]? = some e → e.term = .Block j → S j
  quiet : ∀ {j t n}, S j → HostRules.target g j = some t → Leads g t n →
    ∀ i, S i → keep i = false → declared g i n = none

theorem shown_body {i : graph.Instance} {a : Algorithm} (v : View g acc word (.body i) (.body a)) :
    Shown g acc word i a := by
  cases v with
  | ordinary whole _ _ _ _ props _ _ => exact ⟨_,whole.stored,whole.live,whole.«local»,props⟩
  | family whole _ none' _ _ _ _ =>
    exact ⟨_,whole.stored,whole.live,whole.«local»,by rw [none']; exact .members_nil⟩
  | «alias» whole _ _ props _ _ => exact ⟨_,whole.stored,whole.live,whole.«local»,props⟩
  | native whole _ none' _ _ _ _ _ =>
    exact ⟨_,whole.stored,whole.live,whole.«local»,by rw [none']; exact .members_nil⟩

theorem outside_shown {i : graph.Instance} {a : Algorithm} (h : Shown g acc word i a) (p : Path) :
    outside g i p = p := by
  obtain ⟨_,stored,_,loc,_⟩ := h
  simp [outside,HostRules.rooted,stored,loc]

theorem stamp_root (x : graph.Algorithm) (a : Algorithm) (h : a.declarationId = stamp x) :
    a.isModuleRoot = false := by
  rw [Algorithm.isModuleRoot,h]
  rfl

theorem never_root {i : graph.Instance} {a : Algorithm} (v : View g acc word (.body i) (.body a)) :
    a.isModuleRoot = false := by
  cases v <;> rfl

theorem outer_view {i : graph.Instance} {a : Algorithm} (v : View g acc word (.body i) (.body a))
    (c : List Algorithm) : CoreTree.outer a c = c := by
  rw [CoreTree.outer,never_root v]
  rfl

/-- Both declaration lists give the same answer to a name. -/
theorem declared_lookup (names : Words.Identifies g.names) {i : graph.Instance} {o : Algorithm}
    (h : Shown g acc word i o) {n : graph.Name} (named : Worded g word n) :
    Option.Rel (fun j (p : PropDef) => View g acc word (.body j) (.body p.alg)) (declared g i n)
      (Algorithm.lookupPropDefAny? o (word n)) := by
  obtain ⟨a,stored,live,_,props⟩ := h
  rw [declared,stored,Option.bind_some,live]
  rw [Algorithm.lookupPropDefAny?,KatLang.lookupPropDefAny?]
  generalize a.properties.val = ms at props
  generalize o.props = ds at props
  induction ms generalizing ds with
  | nil => cases props; exact .none
  | cons m ms ih =>
    cases props with
    | @members_cons _ _ p a ds get titled _ view rest =>
      simp only [Bool.false_eq_true,ite_false] at ih ⊢
      rw [List.filterMap_cons,get]
      simp only [List.findSome?_cons,List.find?_cons,property]
      by_cases same : p.name = n
      · subst same
        simpa using Option.Rel.some view
      · have differ : word p.name ≠ word n := fun eq => same ((word_eq names titled named).mp eq)
        simpa [same,differ] using ih _ rest

/-- A stored place and a canonical one. -/
structure Near (g : graph.Graph) (acc : List host.Access) (word : graph.Name → String)
    (keep : graph.Instance → Bool) (S : graph.Instance → Prop) (x : Place) (y : Spot) : Prop where
  inside : S x.id
  view : View g acc word (.body x.id) (.body y.2)
  around : Linked g acc word keep S x.path y.1

theorem Linked.enter {p : Path} {c : List Algorithm} (l : Linked g acc word keep S p c)
    {i : graph.Instance} {o : Algorithm} (h : Shown g acc word i o) (here : S i) :
    Linked g acc word keep S (inside g keep i p) (c ++ [o]) := by
  obtain ⟨js,rfl,all,sub⟩ := l
  refine ⟨i::js,?_,?_,?_⟩
  · rw [inside,outside_shown h,List.filter_cons]
  · rw [List.reverse_append]
    exact .cons h all
  · intro j mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact here
    · exact sub j mem

theorem lexical_near (stock : Stock g keep S) {n : graph.Name} (named : Worded g word n)
    (quiet : ∀ i, S i → keep i = false → declared g i n = none) {p : Path} {c : List Algorithm}
    (l : Linked g acc word keep S p c) :
    Option.Rel (fun x (y : Algorithm × List Algorithm) => Near g acc word keep S x (y.2,y.1))
      (lexical g n p) (KatLang.staticLexicalLookup? c (word n)) := by
  obtain ⟨js,rfl,all,sub⟩ := l
  rw [KatLang.staticLexicalLookup?]
  generalize c.reverse = os at all
  induction all with
  | nil => exact .none
  | @cons i o js os first rest ih =>
    have here := sub i List.mem_cons_self
    have tail := fun j mem => sub j (List.mem_cons_of_mem _ mem)
    have same := declared_lookup stock.names first named
    rw [KatLang.staticLexicalLookup?.go]
    cases on : keep i with
    | false =>
      rw [quiet i here on] at same
      rw [List.filter_cons,on]
      cases hit : Algorithm.lookupPropDefAny? o (word n) with
      | none => simpa using ih tail
      | some q => rw [hit] at same; cases same
    | true =>
      rw [List.filter_cons,on,ite_eq_left rfl,lexical]
      cases found : declared g i n with
      | none =>
        rw [found] at same
        cases hit : Algorithm.lookupPropDefAny? o (word n) with
        | none => simpa using ih tail
        | some q => rw [hit] at same; cases same
      | some j =>
        rw [found] at same
        cases hit : Algorithm.lookupPropDefAny? o (word n) with
        | none => rw [hit] at same; cases same
        | some q =>
          rw [hit] at same
          cases same with
          | some view =>
            refine .some ⟨stock.member here found,view,i::js,?_,?_,sub⟩
            · rw [List.filter_cons,on]
              rfl
            · simpa using List.Forall₂.cons first rest

/-- One step of the canonical walk along a member path. -/
def walk (x : Option (Algorithm × List Algorithm)) (n : Ident) : Option (Algorithm × List Algorithm) :=
  x.bind fun (value,valueChain) => (Algorithm.lookupPropDefAny? value n).map fun prop =>
    (prop.alg,(if value.isModuleRoot then [] else valueChain) ++ [value])

theorem follow_near (stock : Stock g keep S) {ns : List graph.Name}
    (named : ∀ n ∈ ns, Worded g word n) {x : Option Place} {y : Option (Algorithm × List Algorithm)}
    (start : Option.Rel (fun x (y : Algorithm × List Algorithm) => Near g acc word keep S x (y.2,y.1))
      x y) :
    Option.Rel (fun x (y : Algorithm × List Algorithm) => Near g acc word keep S x (y.2,y.1))
      (x.bind (follow g keep ns)) ((ns.map word).foldl walk y) := by
  induction ns generalizing x y with
  | nil =>
    cases start with
    | none => exact .none
    | some near => exact .some near
  | cons n ns ih =>
    have rest := fun m mem => named m (List.mem_cons_of_mem _ mem)
    rw [List.map_cons,List.foldl_cons]
    have next : x.bind (follow g keep (n::ns)) =
        (x.bind fun here => HostRules.member g keep here n).bind (follow g keep ns) := by
      cases x <;> rfl
    rw [next]
    refine ih rest ?_
    cases start with
    | none => exact .none
    | @some x y near =>
      have same := declared_lookup stock.names (shown_body near.view) (named n List.mem_cons_self)
      simp only [Option.bind_some,HostRules.member,walk]
      cases found : declared g x.id n with
      | none =>
        rw [found] at same
        cases hit : Algorithm.lookupPropDefAny? y.1 (word n) with
        | none => exact .none
        | some q => rw [hit] at same; cases same
      | some j =>
        rw [found] at same
        cases hit : Algorithm.lookupPropDefAny? y.1 (word n) with
        | none => rw [hit] at same; cases same
        | some q =>
          rw [hit] at same
          cases same with
          | some view =>
            refine .some ⟨stock.member near.inside found,view,?_⟩
            have := near.around.enter (shown_body near.view) near.inside
            simpa [never_root near.view] using this

theorem node_view {n : graph.Node} {e : Expr} (v : View g acc word (.node n) (.expr e)) :
    ∃ x, g.nodes.val[n.val]? = some x ∧ View g acc word (.term x.term) (.expr e) := by
  cases v with
  | node get view => exact ⟨_,get,view⟩

/-- The head of a member path is viewed by the head of the canonical path. -/
theorem spine_view {t h : graph.Node} {ns : List graph.Name} (path : Spine g t h ns) :
    ∀ {e}, View g acc word (.node t) (.expr e) → ∃ e', View g acc word (.node h) (.expr e') ∧
      Spined e e' (ns.map word) ∧ ∀ n ∈ ns, Worded g word n := by
  induction path with
  | @head n x get stop =>
    intro e v
    refine ⟨e,v,.stop ?_,by simp⟩
    rintro r m f rfl
    obtain ⟨x',get',view⟩ := node_view v
    rw [get] at get'
    cases get'
    generalize shape : x.term = k at view
    cases view with
    | dot _ _ _ supply =>
      cases supply
      exact stop _ _ _ _ shape
  | @dot n x r m s f h ns get shape _ ih =>
    intro e v
    obtain ⟨x',get',view⟩ := node_view v
    rw [get] at get'
    cases get'
    rw [shape] at view
    cases view with
    | dot titled receiver _ supply =>
      cases supply
      obtain ⟨e',view',path,named⟩ := ih receiver
      refine ⟨e',view',?_,?_⟩
      · rw [List.map_append]
        exact .dot path
      · intro k mem
        rcases List.mem_append.mp mem with mem|mem
        · exact named k mem
        · rw [List.mem_singleton] at mem
          subst mem
          exact titled

/-- What an alias target denotes is what the canonical step selects. -/
theorem denotes_near (stock : Stock g keep S) {j : graph.Instance} (here : S j) {t : graph.Node}
    (tar : HostRules.target g j = some t) {a : Algorithm} {c : List Algorithm} {p : Path}
    (l : Linked g acc word keep S p (c ++ [a])) {e : Expr}
    (v : View g acc word (.node t) (.expr e)) {out : Option Place} (den : Denotes g keep p t out) :
    Option.Rel (Near g acc word keep S) out ((KatLang.staticAliasStep? c a e).map Prod.swap) := by
  cases den with
  | @path h ns x path get =>
    obtain ⟨e',view',path',named⟩ := spine_view path v
    have last {x : Option Place} {y : Option (Algorithm × List Algorithm)}
        (r : Option.Rel (fun x (y : Algorithm × List Algorithm) =>
          Near g acc word keep S x (y.2,y.1)) x y) :
        Option.Rel (Near g acc word keep S) (x.map fun x => ⟨x.id,outside g x.id x.path⟩)
          ((y.map fun (value,valueChain) =>
            (value,if value.isModuleRoot then [] else valueChain)).map Prod.swap) := by
      cases r with
      | none => exact .none
      | @some x y near =>
        refine .some ⟨near.inside,near.view,?_⟩
        change Linked g acc word keep S (outside g x.id x.path) _
        rw [outside_shown (shown_body near.view)]
        simpa [never_root near.view] using near.around
    obtain ⟨x',get',term⟩ := node_view view'
    rw [get] at get'
    cases get'
    rw [KatLang.staticAliasStep?,CoreTree.spined_path path']
    generalize shape : x.term = k at term
    cases term with
    | @read n titled =>
      refine last (follow_near stock named ?_)
      exact lexical_near stock titled (stock.quiet here tar ⟨h,ns,x,path,get,shape⟩) l
    | @block i b view =>
      simp only [origin,began,List.isEmpty_map]
      cases bare : ns.isEmpty with
      | true => exact .none
      | false =>
        refine last (follow_near stock named ?_)
        exact .some ⟨stock.block here tar path get shape,view,l⟩
    | _ => exact .none

/-! The end of a chain. -/

/-- One step along a chain of aliases. -/
def Step (g : graph.Graph) (keep : graph.Instance → Bool) (x x' : Place) : Prop :=
  ∃ t, HostRules.target g x.id = some t ∧ Denotes g keep (inside g keep x.id x.path) t (some x')

inductive Ends (g : graph.Graph) (keep : graph.Instance → Bool) : Option Place → Prop where
  | left : Ends g keep none
  | stop {x} : HostRules.target g x.id = none → Ends g keep (some x)
  | hop {x t next} : HostRules.target g x.id = some t →
      Denotes g keep (inside g keep x.id x.path) t next → Ends g keep next → Ends g keep (some x)

/-- A chain that comes back to a place it met before. -/
def Loops (g : graph.Graph) (keep : graph.Instance → Bool) (x : Place) : Prop :=
  ∃ z, Relation.ReflTransGen (Step g keep) x z ∧ Relation.TransGen (Step g keep) z z

theorem chain_split {seen : List Place} {last : Option graph.Node} {o : Option Place}
    {out : Option graph.Node} (c : Chain g keep seen last o out) :
    (seen ≠ [] → last ≠ none) →
    (∀ x, o = some x → ∀ z ∈ seen, Relation.TransGen (Step g keep) z x) →
    (out = none ∧ Ends g keep o) ∨ (out ≠ none ∧ ∃ x, o = some x ∧ Loops g keep x) := by
  induction c with
  | left => exact fun _ _ => .inl ⟨rfl,.left⟩
  | ends none' => exact fun _ _ => .inl ⟨rfl,.stop none'⟩
  | @back seen last x t _ mem =>
    intro full reach
    exact .inr ⟨full (List.ne_nil_of_mem mem),x,rfl,x,.refl,reach x rfl x mem⟩
  | @hop seen last x t next out tar _ den _ ih =>
    intro _ reach
    have one : ∀ x', next = some x' → Step g keep x x' := by
      rintro x' rfl
      exact ⟨t,tar,den⟩
    rcases ih (fun _ => by simp) (by
      intro x' eq z mem
      rcases List.mem_cons.mp mem with rfl|mem
      · exact .single (one x' eq)
      · exact .tail (reach x rfl z mem) (one x' eq)) with ⟨none',done⟩|⟨some',x',eq,z,way,round⟩
    · exact .inl ⟨none',.hop tar den done⟩
    · exact .inr ⟨some',x,rfl,z,.head (one x' eq) way,round⟩

theorem alias_view {i : graph.Instance} {a : Algorithm} (v : View g acc word (.body i) (.body a)) :
    (HostRules.target g i = none ∧ linked a = false) ∨
      ∃ t e s os ds id r, HostRules.target g i = some t ∧ a = .alias s os ds e id r ∧
        View g acc word (.node t) (.expr e) := by
  cases v with
  | ordinary whole kind =>
    refine .inl ⟨?_,rfl⟩
    rw [HostRules.target,HostRules.body,whole.stored,Option.bind_some]
    split
    · next shape =>
      rw [shape] at kind
      cases kind
    · rfl
  | family whole kind =>
    exact .inl ⟨by rw [HostRules.target,HostRules.body,whole.stored,Option.bind_some,kind],rfl⟩
  | native whole kind =>
    exact .inl ⟨by rw [HostRules.target,HostRules.body,whole.stored,Option.bind_some,kind],rfl⟩
  | «alias» whole kind _ _ row _ =>
    exact .inr ⟨_,_,_,_,_,_,_,by rw [HostRules.target,HostRules.body,whole.stored,
      Option.bind_some,kind],rfl,row⟩

theorem hop_near (stock : Stock g keep S) {x : Place} {y : Spot} (near : Near g acc word keep S x y)
    {t : graph.Node} (tar : HostRules.target g x.id = some t) {next : Option Place}
    (den : Denotes g keep (inside g keep x.id x.path) t next) :
    Option.Rel (Near g acc word keep S) next (hop y) := by
  obtain ⟨c,a⟩ := y
  rcases alias_view near.view with ⟨none',_⟩|⟨t',e,s,os,ds,id,r,tar',rfl,row⟩
  · rw [tar] at none'
    cases none'
  · rw [tar] at tar'
    cases tar'
    exact denotes_near stock near.inside tar
      (near.around.enter (shown_body near.view) near.inside) row den

theorem ends_stands (stock : Stock g keep S) {o : Option Place} (h : Ends g keep o) :
    ∀ {x y}, o = some x → Near g acc word keep S x y → ∃ m, stands m y = false := by
  induction h with
  | left => intro _ _ eq; cases eq
  | stop none' =>
    intro x y eq near
    cases eq
    rcases alias_view near.view with ⟨_,plain⟩|⟨t,_,_,_,_,_,_,tar,_⟩
    · exact ⟨0,by simpa [stands,AliasFuel.run] using plain⟩
    · rw [none'] at tar
      cases tar
  | @hop x t next tar den _ ih =>
    intro x' y eq near
    cases eq
    have next' := hop_near stock near tar den
    cases found : hop y with
    | none => exact ⟨1,by rw [AliasFuel.stands_succ,found]; rfl⟩
    | some z =>
      rw [found] at next'
      cases next' with
      | some near' =>
        obtain ⟨m,no⟩ := ih rfl near'
        exact ⟨m+1,by rw [AliasFuel.stands_succ,found]; exact no⟩

theorem Loops.step {x : Place} (h : Loops g keep x) : ∃ x', Step g keep x x' ∧ Loops g keep x' := by
  obtain ⟨z,way,round⟩ := h
  rcases Relation.ReflTransGen.cases_head way with rfl|⟨x',one,rest⟩
  · obtain ⟨x',one,rest⟩ := Relation.TransGen.head'_iff.mp round
    exact ⟨x',one,x,rest,round⟩
  · exact ⟨x',one,z,rest,round⟩

theorem loops_stands (stock : Stock g keep S) (m : Nat) :
    ∀ {x y}, Loops g keep x → Near g acc word keep S x y → stands m y = true := by
  induction m with
  | zero =>
    intro x y loop near
    obtain ⟨x',⟨t,tar,_⟩,_⟩ := loop.step
    rcases alias_view near.view with ⟨none',_⟩|⟨_,_,_,_,_,_,_,_,eq,_⟩
    · rw [tar] at none'
      cases none'
    · rw [stands,AliasFuel.run,Option.any_some,eq]
      rfl
  | succ m ih =>
    intro x y loop near
    obtain ⟨x',⟨t,tar,den⟩,loop'⟩ := loop.step
    have next := hop_near stock near tar den
    rw [AliasFuel.stands_succ]
    cases found : hop y with
    | none => rw [found] at next; cases next
    | some z =>
      rw [found] at next
      cases next with
      | some near' => exact ih loop' near'

/-- A stored chain has a cycle exactly if the canonical chase never ends. -/
theorem chain_stands (stock : Stock g keep S) {x : Place} {y : Spot}
    (near : Near g acc word keep S x y) {out : Option graph.Node}
    (c : Chain g keep [] none (some x) out) : out.isSome = true ↔ ∀ m, stands m y = true := by
  rcases chain_split c (fun no => (no rfl).elim) (by simp) with ⟨rfl,done⟩|⟨some',x',eq,loop⟩
  · obtain ⟨m,no⟩ := ends_stands stock done rfl near
    constructor
    · intro h
      cases h
    · intro all
      rw [all m] at no
      cases no
  · cases eq
    constructor
    · exact fun _ m => loops_stands stock m loop near
    · exact fun _ => Option.isSome_iff_ne_none.mpr some'

end RustM4.HostTree
