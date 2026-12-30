import Proofs.M4.DeclarationsRun
import Proofs.M4.AliasCheck
import Proofs.M4.HostPasses

/-! Every context of the rules is made of bodies of the submission. Each
non-empty suffix of a context is the context that one visited body, or one
supplied parent, gives to what it declares. -/

namespace RustM4.HostRules

open Aeneas.Std katlang_kernel RustM2 Structural Ownership ParentGraph
open Admit.Walk (Table Finishes Surveyed stored Marked)

variable {g : graph.Graph} {d : Network} {root : Part} {keep : graph.Instance → Bool}
  {s : admission.order.Order} {i j k : graph.Instance} {a : graph.Algorithm} {p q : Path}

/-- The graph determines the children of a part. -/
theorem children_same {l : Bool} {x : Part} {xs ys : List Arc}
    (one : Children g l x xs) (two : Children g l x ys) : xs = ys := by
  have members {ids : List graph.Member} {ms ns : List Arc}
      (x : List.Forall₂ (memberEdge g) ids ms) (y : List.Forall₂ (memberEdge g) ids ns) :
      ms = ns := by
    induction x generalizing ns with
    | nil => cases y; rfl
    | cons first _ ih =>
      cases y with
      | cons second rest =>
        obtain ⟨p,a,get,body,rfl⟩ := first
        obtain ⟨p',a',get',body',rfl⟩ := second
        rw [get] at get'
        cases get'
        rw [body] at body'
        cases body'
        rw [ih rest]
  cases one with
  | body get props _ =>
    cases two with
    | body get' props' _ =>
      rw [get] at get'
      cases get'
      rw [members props props']
  | level get view props _ =>
    cases two with
    | level get' view' props' _ =>
      rw [get] at get'
      cases get'
      rw [view] at view'
      cases view'
      rw [members props props']
  | expr get kids =>
    cases two with
    | expr get' kids' =>
      rw [get] at get'
      cases get'
      rw [kids] at kids'
      cases kids'
      rfl
  | rows get =>
    cases two with
    | rows get' =>
      rw [get] at get'
      cases get'
      rfl
  | patterns get =>
    cases two with
    | patterns get' =>
      rw [get] at get'
      cases get'
      rfl
  | head => cases two; rfl

theorem below_edge (table : Table g d) {f : Frame} {cs : List Frame} (here : f.part ∈ d.nodes)
    (b : Below g keep f cs) : ∀ c ∈ cs, ∃ e ∈ d.children f.part, e.part = c.part := by
  have read := table.read _ here
  have found {arcs : List Arc} {p : Path} {names : List graph.Name} {n : Option graph.Name}
      (kids : Children g true f.part arcs) :
      ∀ c ∈ below p names n arcs, ∃ e ∈ d.children f.part, e.part = c.part := by
    intro c mem
    obtain ⟨k,e,get,rfl⟩ := mem_below.mp mem
    exact ⟨e,children_same kids read ▸ List.mem_of_getElem? get,rfl⟩
  cases b with
  | body _ _ kids _ => exact found kids
  | waiting stored wait =>
    rw [table.direct _ (List.mem_of_getElem? stored)] at wait
    cases wait
  | level _ _ kids _ _ => exact found kids
  | expr kids => exact found kids
  | rows kids => exact found kids
  | head => simp
  | patterns => simp

theorem Seen.reached (table : Table g d) (here : root ∈ d.nodes) {f : Frame}
    (h : Seen g keep root f) : Reached d root f.part ∧ f.part ∈ d.nodes := by
  induction h with
  | root => exact ⟨.here,here⟩
  | under _ below mem ih =>
    obtain ⟨e,edge,eq⟩ := below_edge table ih.2 below _ mem
    rw [←eq]
    exact ⟨.next ih.1 (List.mem_map.mpr ⟨e,edge,rfl⟩),table.closed _ ih.2 e edge⟩

theorem arc_frame {arcs : List Arc} {e : Arc} (mem : e ∈ arcs) (p : Path)
    (names : List graph.Name) (n : Option graph.Name) :
    ∃ m, (⟨e.part,p,m⟩ : Frame) ∈ below p names n arcs := by
  obtain ⟨k,get⟩ := List.mem_iff_getElem?.mp mem
  exact ⟨_,mem_below.mpr ⟨k,e,get,rfl⟩⟩

theorem names_total (known : ∀ m ∈ a.properties.val, ∃ v, g.members.val[m.val]? = some v) :
    ∃ names, Names g a names := by
  unfold Names
  generalize a.properties.val = ms at known
  induction ms with
  | nil => exact ⟨[],.nil⟩
  | cons m ms ih =>
    obtain ⟨v,get⟩ := known m List.mem_cons_self
    obtain ⟨names,all⟩ := ih fun x h => known x (List.mem_cons_of_mem _ h)
    exact ⟨v.name::names,.cons ⟨v,get,rfl⟩ all⟩

theorem climb_total (table : Table g d) {xs : List Part} (fin : Finishes d xs) (inside : xs ⊆ d.nodes) :
    ∀ q, preflight.Part.Level q ∈ xs → ∃ vs, Climb g (some q) vs ∧ vs.length ≤ xs.length := by
  induction fin with
  | start => simp
  | @next xs p _ kids ih =>
    intro q mem
    rcases List.mem_append.mp mem with old|last
    · obtain ⟨vs,up,short⟩ := ih (fun _ h => inside (List.mem_append_left _ h)) q old
      exact ⟨vs,up,by simp only [List.length_append,List.length_singleton]; omega⟩
    · have eq := List.mem_singleton.mp last
      subst eq
      have read := table.read _ (inside mem)
      generalize d.children (.Level q) = cs at read kids
      cases read with
      | @level _ v a ms get view props _ =>
        cases up : a.parent with
        | none =>
          exact ⟨[v.view],.level get view (by rw [up];exact .root),by simp⟩
        | some y =>
          have mem' := kids (bare (.Level y)) (by simp [levelEdges,parents,up])
          obtain ⟨vs,above,short⟩ := ih (fun _ h => inside (List.mem_append_left _ h)) y mem'
          exact ⟨v.view::vs,.level get view (by rw [up];exact above),by
            simp only [List.length_append,List.length_cons]; omega⟩

theorem spine_of_children (readers : ∀ p ∈ d.nodes, Children g true p (d.children p))
    {xs : List Part} (fin : Finishes d xs) (inside : xs ⊆ d.nodes) :
    ∀ n, preflight.Part.Expr n ∈ xs → ∃ h ns e, Spine g n h ns ∧ g.nodes.val[h.val]? = some e ∧
      ns.length < xs.length := by
  induction fin with
  | start => simp
  | @next xs p _ kids ih =>
    intro n mem
    rcases List.mem_append.mp mem with old|last
    · obtain ⟨h,ns,e,path,get,short⟩ := ih (fun _ h => inside (List.mem_append_left _ h)) n old
      exact ⟨h,ns,e,path,get,by simp only [List.length_append,List.length_singleton]; omega⟩
    · have eq := List.mem_singleton.mp last
      subst eq
      have read := readers _ (inside mem)
      generalize d.children (.Expr n) = cs at read kids
      cases read with
      | @expr _ e atoms get _ =>
        by_cases path : ∃ r m s f, e.term = .Dot r m s none f
        · obtain ⟨r,m,s,f,shape⟩ := path
          have mem' := kids (rowEdge r) (by simp [termEdges,shape])
          obtain ⟨h,ns,e',path,get',short⟩ :=
            ih (fun _ h => inside (List.mem_append_left _ h)) r mem'
          exact ⟨h,ns ++ [m],e',.dot get shape path,get',by
            simp only [List.length_append,List.length_singleton]; omega⟩
        · exact ⟨n,[],e,.head get fun r m s f eq => path ⟨r,m,s,f,eq⟩,get,by simp⟩

theorem spine_total (table : Table g d) {xs : List Part} (fin : Finishes d xs) (inside : xs ⊆ d.nodes) :
    ∀ n, preflight.Part.Expr n ∈ xs → ∃ h ns e, Spine g n h ns ∧ g.nodes.val[h.val]? = some e ∧
      ns.length < xs.length :=
  spine_of_children (d := d) table.read fin inside

theorem inside_suffix (tail : (j::q) <:+ inside g keep i p) :
    (keep i = true ∧ j::q = i::outside g i p) ∨ (j::q) <:+ p := by
  have rest (h : (j::q) <:+ outside g i p) : (j::q) <:+ p := by
    unfold outside at h
    split at h
    · exact (List.cons_ne_nil _ _ (List.suffix_nil.mp h)).elim
    · exact h
  unfold inside at tail
  split at tail
  next on =>
    rcases List.suffix_cons_iff.mp tail with whole|inner
    · exact .inl ⟨on,whole⟩
    · exact .inr (rest inner)
  · exact .inr (rest tail)

/-- A context is the one that a visited body or a supplied parent gives. -/
def Owned (g : graph.Graph) (keep : graph.Instance → Bool) (root : Part) (j : graph.Instance)
    (q : Path) : Prop :=
  (∃ p n, Seen g keep root ⟨.Body j,p,n⟩ ∧ inside g keep j p = j::q) ∨
  ∃ x v p n, Seen g keep root ⟨.Level x,p,n⟩ ∧ g.levels.val[x.val]? = some v ∧ v.view = j ∧
    Around g keep (some x) (j::q)

theorem around_same {x : Option graph.Parent} (one : Around g keep x p) (two : Around g keep x q) :
    p = q := by
  induction one generalizing q with
  | root => cases two; rfl
  | level get stored _ ih =>
    cases two with
    | level get' stored' rest =>
      rw [get] at get'
      cases get'
      rw [stored] at stored'
      cases stored'
      rw [ih rest]

theorem level_below (table : Table g d) {x : graph.Parent} (here : preflight.Part.Level x ∈ d.nodes)
    {r : Path} (up : Around g keep (some x) r) (p : Path) (n : Option graph.Name) :
    ∃ v a ms names, g.levels.val[x.val]? = some v ∧ body g v.view = some a ∧
      List.Forall₂ (memberEdge g) a.properties.val ms ∧
      Below g keep ⟨.Level x,p,n⟩ (below r names none (levelEdges a ms true)) := by
  have read := table.read _ here
  generalize d.children (.Level x) = cs at read
  cases read with
  | @level _ v a ms get view props size =>
    obtain ⟨names,named⟩ := names_total (known_members props)
    exact ⟨v,a,ms,names,get,view,props,.level get view (.level get view props size) named up⟩

theorem around_owned (table : Table g d) (here : root ∈ d.nodes) {x : graph.Parent} {r p : Path}
    {n : Option graph.Name} (up : Around g keep (some x) r)
    (seen : Seen g keep root ⟨.Level x,p,n⟩) :
    ∀ j q, (j::q) <:+ r → Owned g keep root j q := by
  generalize eq : some x = y at up
  induction up generalizing x p n with
  | root => cases eq
  | @level y v a r get view above ih =>
    cases eq
    intro j q tail
    rcases inside_suffix tail with ⟨on,whole⟩|inner
    · have same : j::q = inside g keep v.view r := by rw [whole]; simp [inside,on]
      have title := (List.cons.inj whole).1
      exact .inr ⟨y,v,p,n,seen,get,title.symm,by rw [same];exact .level get view above⟩
    · cases next : a.parent with
      | none =>
        rw [next] at above
        cases above
        exact (List.cons_ne_nil _ _ (List.suffix_nil.mp inner)).elim
      | some z =>
        obtain ⟨v',a',ms,names,get',view',_,down⟩ :=
          level_below (keep := keep) table (seen.reached table here).2 (.level get view above) p n
        rw [get] at get'
        cases get'
        rw [view] at view'
        cases view'
        obtain ⟨m,mem⟩ := arc_frame (e := bare (.Level z)) (arcs := levelEdges a ms true)
          (by simp [levelEdges,parents,next]) (inside g keep v.view r) names none
        exact ih (seen.under down mem) next.symm j q inner

theorem owned (table : Table g d) (here : root ∈ d.nodes) {f : Frame}
    (h : Seen g keep root f) : ∀ j q, (j::q) <:+ f.path → Owned g keep root j q := by
  induction h with
  | root =>
    intro j q tail
    exact (List.cons_ne_nil _ _ (List.suffix_nil.mp tail)).elim
  | @under f cs c seen down mem ih =>
    intro j q tail
    cases down with
    | @body i p n a arcs names stored live kids named =>
      rw [(twin (p := []) (n := n) mem).1] at tail
      rcases inside_suffix tail with ⟨on,whole⟩|inner
      · have title := (List.cons.inj whole).1
        subst title
        exact .inl ⟨p,n,seen,by rw [whole]; simp [inside,on]⟩
      · exact ih j q inner
    | @waiting i p n a stored wait =>
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp mem
      exact (List.cons_ne_nil _ _ (List.suffix_nil.mp tail)).elim
    | @level x p n v a r arcs names get view kids named up =>
      rw [(twin (p := []) (n := n) mem).1] at tail
      exact around_owned table here up seen j q tail
    | @expr x p n arcs kids =>
      rw [(twin (p := []) (n := n) mem).1] at tail
      exact ih j q tail
    | @rows x b p n arcs kids =>
      rw [(twin (p := []) (n := n) mem).1] at tail
      exact ih j q tail
    | head => cases mem
    | patterns => cases mem

theorem declared_member (stored : body g i = some a) {n : graph.Name}
    (decl : declared g i n = some k) :
    ∃ m ∈ a.properties.val, ∃ v, g.members.val[m.val]? = some v ∧ v.body = k := by
  rw [declared,stored,Option.bind_some] at decl
  split at decl
  · cases decl
  · obtain ⟨v,mem,hit⟩ := List.exists_of_findSome?_eq_some decl
    obtain ⟨m,there,get⟩ := List.mem_filterMap.mp mem
    split at hit
    · exact ⟨m,there,v,get,Option.some.inj hit⟩
    · cases hit

theorem member_arc {ids : List graph.Member} {ms : List Arc}
    (props : List.Forall₂ (memberEdge g) ids ms) {m : graph.Member} (mem : m ∈ ids)
    {v : graph.Property} (get : g.members.val[m.val]? = some v) :
    ∃ e ∈ ms, e.part = .Body v.body := by
  induction props with
  | nil => cases mem
  | cons one _ ih =>
    rcases List.mem_cons.mp mem with rfl|mem
    · obtain ⟨v',a,get',_,rfl⟩ := one
      rw [get] at get'
      cases get'
      exact ⟨_,List.mem_cons_self,rfl⟩
    · obtain ⟨e,there,eq⟩ := ih mem
      exact ⟨e,List.mem_cons_of_mem _ there,eq⟩

theorem body_below (table : Table g d) (here : preflight.Part.Body i ∈ d.nodes) (p : Path)
    (n : Option graph.Name) :
    ∃ a ms names, body g i = some a ∧ a.pending = false ∧
      List.Forall₂ (memberEdge g) a.properties.val ms ∧
      Below g keep ⟨.Body i,p,n⟩ (below (inside g keep i p) names n (bodyEdges a ms true)) := by
  have read := table.read _ here
  generalize d.children (.Body i) = cs at read
  cases read with
  | @body _ a ms stored props size =>
    obtain ⟨names,named⟩ := names_total (known_members props)
    have live := table.direct _ (List.mem_of_getElem? stored)
    exact ⟨a,ms,names,stored,live,props,.body stored live (.body stored props size) named⟩

theorem Occurs.member (table : Table g d) (here : root ∈ d.nodes) (at' : Occurs g keep root i p)
    {n : graph.Name} (decl : declared g i n = some k) :
    Occurs g keep root k (inside g keep i p) := by
  obtain ⟨m,seen⟩ := at'
  obtain ⟨a,ms,names,stored,_,props,down⟩ :=
    body_below (keep := keep) table (seen.reached table here).2 p m
  obtain ⟨m',mem,v,get,rfl⟩ := declared_member stored decl
  obtain ⟨e,there,eq⟩ := member_arc props mem get
  obtain ⟨l,frame⟩ := arc_frame (arcs := bodyEdges a ms true) (e := e)
    (by simp [bodyEdges,contents,there]) (inside g keep i p) names m
  rw [eq] at frame
  exact ⟨l,seen.under down frame⟩

theorem Owned.member (table : Table g d) (here : root ∈ d.nodes) (at' : Owned g keep root j q)
    {n : graph.Name} (decl : declared g j n = some k) : Occurs g keep root k (j::q) := by
  rcases at' with ⟨p,m,seen,eq⟩|⟨x,v,p,m,seen,get,rfl,up⟩
  · rw [←eq]
    exact Occurs.member table here ⟨m,seen⟩ decl
  · obtain ⟨v',a,ms,names,get',stored,props,down⟩ :=
      level_below table (seen.reached table here).2 up p m
    rw [get] at get'
    cases get'
    obtain ⟨m',mem,w,read,rfl⟩ := declared_member stored decl
    obtain ⟨e,there,eq⟩ := member_arc props mem read
    obtain ⟨l,frame⟩ := arc_frame (arcs := levelEdges a ms true) (e := e)
      (by simp [levelEdges,levelContents,there]) (v.view::q) names none
    rw [eq] at frame
    exact ⟨l,seen.under down frame⟩

theorem Owned.submitted (table : Table g d) (here : root ∈ d.nodes)
    (at' : Owned g keep root j q) : Submitted g d root j := by
  rcases at' with ⟨p,m,seen,_⟩|⟨x,v,p,m,seen,get,rfl,_⟩
  · exact ⟨_,(seen.reached table here).1,rfl⟩
  · exact ⟨_,(seen.reached table here).1,by simp [stored,get]⟩

theorem spine_seen (table : Table g d) (here : root ∈ d.nodes) {t h : graph.Node}
    {ns : List graph.Name} (path : Spine g t h ns) {n : Option graph.Name}
    (seen : Seen g keep root ⟨.Expr t,p,n⟩) : ∃ m, Seen g keep root ⟨.Expr h,p,m⟩ := by
  induction path generalizing n with
  | head => exact ⟨n,seen⟩
  | @dot t e r m s f h ns get shape _ ih =>
    have read := table.read _ (seen.reached table here).2
    generalize d.children (.Expr t) = cs at read
    cases read with
    | @expr _ e' atoms get' kids =>
      have same := get
      rw [get'] at same
      cases same
      obtain ⟨l,frame⟩ := arc_frame (arcs := termEdges e.term atoms) (e := rowEdge r)
        (by simp [termEdges,shape]) p [] none
      exact ih (seen.under (.expr (.expr get' kids)) frame)

theorem Occurs.target (table : Table g d) (here : root ∈ d.nodes) (at' : Occurs g keep root i p)
    {t : graph.Node} (tar : target g i = some t) :
    ∃ n, Seen g keep root ⟨.Expr t,inside g keep i p,n⟩ := by
  obtain ⟨m,seen⟩ := at'
  obtain ⟨a,ms,names,stored,_,_,down⟩ :=
    body_below (keep := keep) table (seen.reached table here).2 p m
  have kind : ∃ r b, a.kind = .Alias t r b := by
    rw [HostRules.target,stored,Option.bind_some] at tar
    cases kind : a.kind <;> simp [kind] at tar
    subst tar
    exact ⟨_,_,rfl⟩
  obtain ⟨r,b,kind⟩ := kind
  obtain ⟨l,frame⟩ := arc_frame (arcs := bodyEdges a ms true) (e := rowEdge t)
    (by simp [bodyEdges,contents,payload,kind]) (inside g keep i p) names m
  exact ⟨l,seen.under down frame⟩

theorem Occurs.block (table : Table g d) (here : root ∈ d.nodes) (at' : Occurs g keep root i p)
    {t h : graph.Node} {ns : List graph.Name} {e : graph.Expression}
    (tar : HostRules.target g i = some t) (path : Spine g t h ns)
    (get : g.nodes.val[h.val]? = some e) (shape : e.term = .Block j) :
    Occurs g keep root j (inside g keep i p) := by
  obtain ⟨n,seen⟩ := at'.target table here tar
  obtain ⟨m,seen⟩ := spine_seen table here path seen
  have read := table.read _ (seen.reached table here).2
  generalize d.children (.Expr h) = cs at read
  cases read with
  | @expr _ e' atoms get' kids =>
    have same := get
    rw [get'] at same
    cases same
    obtain ⟨l,frame⟩ := arc_frame (arcs := termEdges e.term atoms) (e := bare (.Body j))
      (by simp [termEdges,shape]) (inside g keep i p) [] none
    exact ⟨l,seen.under (.expr (.expr get' kids)) frame⟩

/-- Everything that an alias chain relies on comes from the submission. -/
theorem field (table : Table g d) (here : root ∈ d.nodes) (sv : Surveyed g d root s)
    (marks : ∀ i, keep i = true ↔ Entry s.active i 0#usize ()) :
    Field g s keep (Occurs g keep root) where
  listing := ⟨sv.active,marks⟩
  table := sv.members
  stored := by
    rintro i p ⟨n,seen⟩
    obtain ⟨a,_,_,get,_⟩ := body_below (keep := keep) table (seen.reached table here).2 p n
    exact ⟨a,get⟩
  names := by
    rintro i p ⟨n,seen⟩
    exact sv.names i ⟨_,(seen.reached table here).1,rfl⟩
  around := by
    rintro i p j q ⟨n,seen⟩ tail
    have own : Owned g keep root j q := by
      rcases inside_suffix tail with ⟨on,whole⟩|inner
      · have title := (List.cons.inj whole).1
        subst title
        exact .inl ⟨p,n,seen,by rw [whole]; simp [inside,on]⟩
      · exact owned table here seen j q inner
    exact ⟨sv.names j (own.submitted table here),fun n k decl => own.member table here decl⟩
  member := fun at' decl => at'.member table here decl
  block := fun at' tar path get shape => at'.block table here tar path get shape
  deep := by
    intro i p t at' tar
    obtain ⟨n,seen⟩ := at'.target table here tar
    have inside' : s.after.val ⊆ d.nodes := by
      have stay : ∀ x, Reached d root x → x ∈ d.nodes := by
        intro x hit
        induction hit with
        | here => exact here
        | next _ step ih =>
          obtain ⟨e,edge,rfl⟩ := List.mem_map.mp step
          exact table.closed _ ih e edge
      exact fun x mem => stay x ((sv.reached x).mp mem)
    obtain ⟨h,ns,e,path,get,short⟩ := spine_total table sv.finished inside' t
      ((sv.reached _).mpr (seen.reached table here).1)
    exact ⟨h,ns,e,path,get,lt_of_lt_of_le short s.after.property⟩

end RustM4.HostRules
