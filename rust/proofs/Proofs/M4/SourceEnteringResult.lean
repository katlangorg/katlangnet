import Proofs.M4.SourceEnteringCopy
import Proofs.M4.SourceEnteringLoads

/-! What the copier leaves for the second load: valid stored handles, room for the files
that can still come, and the copied clause as a tree with the same shape as its text. -/

namespace RustM4.Configured.SourceEntering

open Aeneas Aeneas.Std Result katlang_kernel RustM3.Projection Clauses Clauses.CopyWalk
open materialization.copy
open Host.Storage (TermAddress InRange)
open SourceAdmission SourceAdmission.SourceBranches
open SourceImage SourceImage.Discovery

/-- A finite tree that enters no module, with the steps and the slots of its scan. -/
inductive Plain (g : graph.Graph) : List Job → Nat → Nat → Prop where
  | empty : Plain g [] 0 0
  | body {b : graph.Instance} {a xs k m u v} :
      g.bodies.val[b.val]? = some a → a.module = none → Plain g (contents g a) k u →
      Plain g xs m v → Plain g (.body b :: xs) (k + m + 1) (u + v + 1)
  | row {n : graph.Node} {e xs k m u v} :
      g.nodes.val[n.val]? = some e → Plain g [nested n e.term] k u → Plain g xs m v →
      Plain g (.row n :: xs) (k + m + 1) (u + v)
  | rest {n : graph.Node} {i : Usize} {e es xs k m u v} :
      g.nodes.val[n.val]? = some e → Ownership.children g e.term = some es →
      Plain g (operands n i es[i.val]?) k u → Plain g xs m v →
      Plain g (.rest n i :: xs) (k + m + 1) (u + v + terminal es i)

variable {a g h : graph.Graph} {text : Slice materialization.Original} {b : Budget a text}
  {c d : Copies} {limit : Nat} {left : List graph.Instance}

/-- No body of a plain tree is a module. -/
private theorem Plain.own {js : List Job} {k u : Nat} (tree : Plain g js k u) :
    ∀ i : graph.Instance, .body i ∈ js → ∃ x, g.bodies.val[i.val]? = some x ∧ x.module = none := by
  induction tree with
  | empty => simp
  | body read none _ _ _ ih =>
    intro i mem
    rcases List.mem_cons.mp mem with eq | old
    · cases eq
      exact ⟨_,read,none⟩
    exact ih i old
  | row _ _ _ _ ih | rest _ _ _ _ _ ih =>
    intro i mem
    rcases List.mem_cons.mp mem with eq | old
    · cases eq
    exact ih i old

/-- A step of the scan next to the same step in the copy. -/
def Follows (d : Copies) : Job → Job → Prop
  | .body i, .body j => Housed d i j
  | .row n, .row m => Placed d n m
  | .rest n i, .rest m k => Placed d n m ∧ k = i
  | _, _ => False

private theorem rows_follow {r s : graph.Rows} (tables : Tables g a)
    {us : alloc.vec.Vec graph.Node} (read : g.rows.val[r.val]? = some us)
    (copy : RowCopy a h d r s) : List.Forall₂ (Follows d) (rowJobs g r) (rowJobs h s) := by
  obtain ⟨vs,ws,source,place,each⟩ := copy
  cases Option.some.inj ((at_old tables.rows read).symm.trans source)
  simp only [rowJobs,read,place,Option.map_some,Option.getD_some]
  rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff]
  exact each

/-- The copy of a tree is a tree of the same size. -/
theorem Copying.forest {l : graph.Graph} (done : Copying b h d [] limit left)
    (lists : BodyLists l a) (tables : Tables l a) (saved : Headers l text)
    (edges : ∀ x ∈ l.bodies.val, x.opens.val < l.rows.val.length ∧ x.output.val < l.rows.val.length)
    {js : List Job} {k u : Nat} (tree : Plain l js k u) :
    ∀ ks, List.Forall₂ (Follows d) js ks → Compact h ks k u := by
  induction tree with
  | empty =>
    intro ks each
    cases each
    exact .empty
  | @body i x xs k m _ _ read own inside _ ih tail =>
    intro ks each
    obtain ⟨y,ks,head,rest,rfl⟩ := List.forall₂_cons_left_iff.mp each
    cases y with
    | row | rest => exact head.elim
    | body j =>
      rcases done.homes i j head with ⟨wait,_⟩ | ⟨_,z,o,y,full⟩
      · simp [waiting] at wait
      have header := saved i x read
      cases Option.some.inj (full.saved.symm.trans header)
      have fields : Access.Placement.retained z = Access.Placement.retained x := by
        have same := congrArg (·[i.val]?) lists.fields
        simp only [List.getElem?_map,read,full.source,Option.map_some] at same
        exact Option.some.inj same
      have props : z.properties = x.properties := (congrArg (·.properties) fields :)
      have arms : z.arms = x.arms := (congrArg (·.arms) fields :)
      obtain ⟨one,two⟩ := edges x (List.mem_of_getElem? read)
      have first := rows_follow tables (List.getElem?_eq_getElem one) full.opens
      have last := rows_follow tables (List.getElem?_eq_getElem two) full.output
      have settle : ∀ {p q : graph.Instance}, .body p ∈ contents l x → Settles a d p q →
          Housed d p q := by
        intro p q mem hit
        refine hit.resolve_right fun miss => ?_
        obtain ⟨w,at_,none⟩ := inside.own p mem
        have other := congrArg (·[p.val]?) lists.fields
        simp only [List.getElem?_map,at_,Option.map_some] at other
        obtain ⟨v,found,eq⟩ := Option.map_eq_some_iff.mp other
        have module : v.module = w.module := (congrArg (·.module) eq :)
        exact miss.2 v found (module.trans none)
      refine .body full.place (ih _ ?_) (tail _ rest)
      have kind : y.kind = x.kind := full.kind
      unfold Discovery.contents at settle ⊢
      refine List.rel_append first ?_
      have clauses : x.kind = .Family → List.Forall₂ (Follows d) (x.arms.val.map armJob)
          (y.arms.val.map armJob) := by
        intro eq
        rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff]
        have each := full.arms
        rw [arms] at each
        refine ((List.forall₂_and_left _ _).mpr
          ⟨fun p (mem : p ∈ x.arms.val) => mem,each⟩).imp ?_
        rintro p q ⟨mem,_,hit⟩
        refine settle ?_ hit
        simp only [eq]
        exact List.mem_append_right _ (List.mem_map_of_mem mem)
      have others : x.kind ≠ .Family →
          List.Forall₂ (Follows d) (x.properties.val.map (propJob l) ++ rowJobs l x.output)
            (y.properties.val.map (propJob h) ++ rowJobs h y.output) := by
        intro ne
        refine List.rel_append ?_ last
        rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff]
        have each := full.properties
        rw [props] at each
        refine ((List.forall₂_and_left _ _).mpr
          ⟨fun p (mem : p ∈ x.properties.val) => mem,each⟩).imp ?_
        rintro p q ⟨mem,u,v,source,place,_,hit⟩
        rw [lists.members] at source
        have left : propJob l p = .body u.body := by simp only [propJob,source]
        have right : propJob h q = .body v.body := by simp only [propJob,place]
        rw [left,right]
        refine settle ?_ hit
        have at_ : Job.body u.body ∈ x.properties.val.map (propJob l) :=
          List.mem_map.mpr ⟨p,mem,left⟩
        cases family : x.kind <;> first
          | exact absurd family ne
          | exact List.mem_append_right _ (List.mem_append_left _ at_)
      rw [kind]
      cases family : x.kind <;> first
        | exact clauses family
        | exact others (by rw [family]; exact fun no => by cases no)
  | @row n e xs k m _ _ read inside _ ih tail =>
    intro ks each
    obtain ⟨y,ks,head,rest,rfl⟩ := List.forall₂_cons_left_iff.mp each
    cases y with
    | body | rest => exact head.elim
    | row q =>
      obtain ⟨e',f,es,fs,source,place,_,_,_,block,plain⟩ := done.placed n q head
      cases Option.some.inj ((at_old tables.nodes read).symm.trans source)
      refine .row place (ih _ (.cons ?_ .nil)) (tail _ rest)
      by_cases inner : ∃ i, e.term = .Block i
      · obtain ⟨i,term⟩ := inner
        obtain ⟨j,same,hit⟩ := block i term
        rw [term] at inside ⊢
        rw [same]
        refine hit.resolve_right fun miss => ?_
        obtain ⟨w,at_,none⟩ := inside.own i (List.mem_singleton_self _)
        have other := congrArg (·[i.val]?) lists.fields
        simp only [List.getElem?_map,at_,Option.map_some] at other
        obtain ⟨v,found,eq⟩ := Option.map_eq_some_iff.mp other
        have module : v.module = w.module := (congrArg (·.module) eq :)
        exact miss.2 v found (module.trans none)
      have leaf : ∀ i, e.term ≠ .Block i := fun i eq => inner ⟨i,eq⟩
      have still := plain leaf
      have one : nested n e.term = .rest n 0#usize := by
        cases term : e.term <;> first | rfl | exact absurd term (leaf _)
      have two : nested q f.term = .rest q 0#usize := by
        cases term : f.term <;> first | rfl | exact absurd term (still _)
      rw [one,two]
      exact ⟨head,rfl⟩
  | @rest n i e es xs k m _ _ read order inside _ ih tail =>
    intro ks each
    obtain ⟨y,ks,head,rest,rfl⟩ := List.forall₂_cons_left_iff.mp each
    cases y with
    | body | row => exact head.elim
    | rest q i' =>
      obtain ⟨hit,rfl⟩ := head
      obtain ⟨e',f,es',fs,source,place,kids,more,pairs,_,_⟩ := done.placed n q hit
      cases Option.some.inj ((at_old tables.nodes read).symm.trans source)
      have same : Ownership.children a e.term = some es := by
        exact children_later tables.rows tables.links order
      cases Option.some.inj (same.symm.trans kids)
      have size : terminal es i' = terminal fs i' := by
        unfold terminal
        have := pairs.length_eq
        by_cases low : i'.val < es.length
        · rw [List.getElem?_eq_getElem low,List.getElem?_eq_getElem (by omega)]
          rfl
        rw [List.getElem?_eq_none (Nat.le_of_not_lt low),List.getElem?_eq_none (by omega)]
      rw [size]
      refine .rest place more (ih _ ?_) (tail _ rest)
      by_cases low : i'.val < es.length
      · have high : i'.val < fs.length := by rw [← pairs.length_eq]; exact low
        have pair := List.Forall₂.get pairs low high
        rw [List.getElem?_eq_getElem low,List.getElem?_eq_getElem high]
        obtain ⟨one,two⟩ := pair
        simp only [List.get_eq_getElem] at one two
        generalize es[i'.val] = u at one two
        generalize fs[i'.val] = v at one two
        obtain ⟨u,s⟩ := u
        obtain ⟨v,t⟩ := v
        cases two
        have step : Follows d (.rest n (RustM3.Layout.inc i'))
          (.rest q (RustM3.Layout.inc i')) := ⟨hit,rfl⟩
        rcases s with s | s
        · exact .cons one (.cons step .nil)
        cases s <;> first | exact .cons step .nil | exact .cons one (.cons step .nil)
      have high : ¬i'.val < fs.length := by rw [← pairs.length_eq]; exact low
      rw [List.getElem?_eq_none (Nat.le_of_not_lt low),
        List.getElem?_eq_none (Nat.le_of_not_lt high)]
      exact .nil

private theorem right_member {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (each : List.Forall₂ R xs ys) : ∀ y ∈ ys, ∃ x ∈ xs, R x y := by
  induction each with
  | nil => simp
  | cons hit _ ih =>
    intro y mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact ⟨_,List.mem_cons_self,hit⟩
    obtain ⟨x,at_,hit⟩ := ih y old
    exact ⟨x,List.mem_cons_of_mem _ at_,hit⟩

/-- Each body of the result is an old one or the copy of one. -/
private theorem Copying.sort (done : Copying b h d [] limit left) {k : Nat} {x : graph.Algorithm}
    (at_ : h.bodies.val[k]? = some x) : a.bodies.val[k]? = some x ∨
      ∃ i j : graph.Instance, ∃ z o, j.val = k ∧ Finished a text h d i j z o x := by
  by_cases low : k < a.bodies.val.length
  · have get := List.getElem?_eq_getElem low
    exact .inl (get.trans ((at_old done.state.kept.bodies get).symm.trans at_))
  obtain ⟨i,j,eq,hit⟩ := done.onto k (Nat.le_of_not_lt low) (List.getElem?_eq_some_iff.mp at_).choose
  rcases done.homes i j hit with ⟨wait,_⟩ | ⟨_,z,o,y,full⟩
  · simp [waiting] at wait
  have place := full.place
  rw [eq] at place
  cases Option.some.inj (place.symm.trans at_)
  exact .inr ⟨i,j,z,o,eq,full⟩

/-- The heads that were saved name stored groups and expressions. -/
def Headed (a : graph.Graph) (text : Slice materialization.Original) : Prop :=
  ∀ (i : graph.Instance) x o, a.bodies.val[i.val]? = some x → text.val[i.val]? = some o →
    o.parameters.val < a.patterns.val.length ∧
    match o.kind with
    | .Alias n _ _ => n.val < a.nodes.val.length
    | _ => True

private theorem cells_seats (g : graph.Graph) : Host.Storage.cells g =
    seats g + g.levels.val.length + 2 * g.patterns.val.length := by
  unfold Host.Storage.cells seats
  omega

private theorem Copying.cells (done : Copying b h d [] limit left) :
    (2 * Host.Storage.cells h : Nat) ≤ (2 * Host.Storage.cells a : Nat) + 3 * limit := by
  have fill := done.fill.seats
  obtain ⟨levels,_,patterns,_⟩ := done.same
  rw [cells_seats,cells_seats,levels,patterns]
  omega

private theorem Copying.bodies (done : Copying b h d [] limit left) (old : GraphAccess a)
    (heads : Headed a text) : ∀ x ∈ h.bodies.val, Host.Bounds.Body h h.bodies.val.length x ∧
      (∀ m ∈ x.properties.val, m.val < h.members.val.length) ∧
      ∃ z ∈ a.bodies.val, z.properties.val.length = x.properties.val.length ∧
        z.arms.val.length = x.arms.val.length := by
  obtain ⟨levels,_,patterns,_⟩ := done.same
  have kept := done.state.kept
  have nodes := kept.nodes.length_le
  have rows := kept.rows.length_le
  have members := kept.members.length_le
  have bodies := kept.bodies.length_le
  intro x mem
  obtain ⟨k,at_⟩ := List.mem_iff_getElem?.mp mem
  rcases done.sort at_ with prior | ⟨i,j,z,o,_,full⟩
  · have inside := List.mem_of_getElem? prior
    obtain ⟨one,two,three,four,five,six⟩ := old.edges.entries x inside
    refine ⟨⟨one.trans_le rows,two.trans_le rows,by rw [patterns]; exact three,
      by rw [levels]; exact four,?_,fun arm hit => ⟨(six arm hit).1.trans_le bodies,
        by rw [patterns]; exact (six arm hit).2⟩⟩,
      fun m hit => (old.edges.properties x inside m hit).trans_le members,x,inside,rfl,rfl⟩
    generalize x.kind = kind at five ⊢
    cases kind <;> first | exact trivial | exact Nat.lt_of_lt_of_le five nodes
  have inside := List.mem_of_getElem? full.source
  obtain ⟨_,_,_,four,_,six⟩ := old.edges.entries z inside
  obtain ⟨params,kind⟩ := heads i z o full.source full.saved
  obtain ⟨_,_,_,first,_⟩ := full.opens
  obtain ⟨_,_,_,second,_⟩ := full.output
  refine ⟨⟨(List.getElem?_eq_some_iff.mp first).choose,
    (List.getElem?_eq_some_iff.mp second).choose,by rw [full.parameters,patterns]; exact params,
    by rw [full.parent,levels]; exact four,?_,?_⟩,?_,z,inside,full.properties.length_eq,
    full.arms.length_eq⟩
  · rw [full.kind]
    generalize o.kind = form at kind ⊢
    cases form <;> first | exact trivial | exact Nat.lt_of_lt_of_le kind nodes
  · intro arm hit
    obtain ⟨p,at_,same,hit⟩ := right_member full.arms arm hit
    refine ⟨?_,by rw [same,patterns]; exact (six p at_).2⟩
    rcases hit with hit | ⟨eq,_⟩
    · exact done.state.ok.targets _ _ hit
    rw [eq]
    exact (six p at_).1.trans_le bodies
  intro m hit
  obtain ⟨_,_,_,_,_,place,_⟩ := right_member full.properties m hit
  exact (List.getElem?_eq_some_iff.mp place).choose

/-- The copy keeps every stored handle valid. -/
theorem Copying.access (done : Copying b h d [] limit left) (old : GraphAccess a)
    (heads : Headed a text)
    (room : (2 * Host.Storage.cells a : Nat) + 3 * limit + 4 ≤ 2 * Usize.max) : GraphAccess h := by
  have valid := done.bodies old heads
  obtain ⟨levels,_,patterns,_⟩ := done.same
  have kept := done.state.kept
  have cells := done.cells
  refine ⟨⟨by rw [patterns]; exact old.edges.groups,fun x mem => (valid x mem).2.1,?_,
    ⟨by rw [List.length_nil]; omega,?_,by simp,fun v mem => (done.chains v mem).1⟩,le_rfl,
    fun x mem => (valid x mem).1,done.members,fun e mem => (done.nodes e mem).1,done.rows,
    fun v mem => (done.chains v mem).2,?_⟩,⟨fun x mem => (valid x mem).1.1,
    fun x mem => (valid x mem).1.2.1,fun x mem => (valid x mem).2.1,
    fun e mem => (done.nodes e mem).2,?_⟩⟩
  · rw [levels]
    exact fun l mem => (old.edges.levels l mem).trans_le kept.bodies.length_le
  · intro x mem
    obtain ⟨_,_,z,inside,one,two⟩ := valid x mem
    rw [← one,← two]
    exact old.edges.room.arms z inside
  · rw [patterns]
    intro ps mem p hit
    have inside := old.edges.patternsAt ps mem p hit
    change InRange a (.Patterns _) at inside
    change InRange h (.Patterns _)
    change _ < h.patterns.val.length
    rw [patterns]
    exact inside
  intro e mem f r term
  rcases (done.nodes e mem).1 with entry | ⟨_,eq⟩
  · rw [term] at entry
    cases entry with
    | ordinary inside => exact inside.1
  rw [term] at eq
  cases eq

/-- The graph with the copy is ready for the second load. -/
theorem Copying.poised (done : Copying b h d [] limit left) (old : GraphAccess a)
    (heads : Headed a text) (stored : Stored a) (counted : Lowering.Counted a)
    (space : Lowering.Space a (3187750000 + limit))
    (links : a.links.val.length + (3187750000 + limit) ≤ Usize.max)
    {credit : Nat}
    (cells : (2 * Host.Storage.cells a : Nat) + 3 * limit + 2 * credit + 4 ≤ 2 * Usize.max)
    (narrow : ∃ p, Absent.Narrow a p ∧ p + credit + 4 ≤ Usize.max) {j : graph.Instance}
    (tree : ∃ k u, Compact h [.body j] k u ∧ u + 3187750000 ≤ Usize.max) : Poised h j credit := by
  have kept := done.state.kept
  obtain ⟨levels,words,patterns,identity⟩ := done.same
  obtain ⟨_,_,_,_,_,_⟩ := done.fill
  have size := done.cells
  have valid := done.bodies old heads
  refine ⟨⟨stored.empty.imp fun _ hit => ⟨at_old kept.rows hit.1,hit.2⟩,?_,?_,?_⟩,
    done.access old heads (by omega),?_,?_,by omega,⟨by omega,?_,fun v mem => (done.chains v mem).1⟩,
    tree⟩
  · unfold Absent.Wiring.Nested
    rw [patterns]
    exact stored.nested
  · rw [levels]
    exact stored.members.1
  · intro i x read m mem
    rcases done.sort read with prior | ⟨k,l,z,o,eq,full⟩
    · obtain ⟨p,get,owner⟩ := stored.members.2 i x prior m mem
      exact ⟨p,at_old kept.members get,owner⟩
    obtain ⟨_,_,_,q,_,place,owner,_⟩ := right_member full.properties m mem
    exact ⟨q,place,owner.trans (UScalar.eq_of_val_eq eq)⟩
  · intro i x read
    obtain ⟨_,_,z,inside,one,_⟩ := valid x (List.mem_of_getElem? read)
    obtain ⟨k,at_⟩ := List.mem_iff_getElem?.mp inside
    have low := (List.getElem?_eq_some_iff.mp at_).choose
    have fit : k < 2 ^ UScalarTy.Usize.numBits := by
      have := a.bodies.property
      simp only [Usize.max,Usize.numBits] at this ⊢
      omega
    have := counted (Usize.ofNatCore k fit) z at_
    rw [← one]
    exact this.trans kept.members.length_le
  · obtain ⟨_,_,_,_,_,_,_⟩ := space
    exact ⟨by rw [words]; omega,by omega,by omega,by rw [patterns]; omega,by omega,by omega,
      by rw [identity]; omega⟩
  obtain ⟨p,fan,room⟩ := narrow
  refine ⟨p,fun x mem => ?_,room⟩
  obtain ⟨_,_,z,inside,one,two⟩ := valid x mem
  have := fan z inside
  unfold Absent.fanout at this ⊢
  rw [← one,← two]
  exact this

private theorem flagged {i : graph.Instance} {x : graph.Algorithm} {flag : Bool} {js : List Job}
    {k u : Nat} (read : g.bodies.val[i.val]? = some x) (tree : Compact g js k u) :
    Compact (Lowering.put g i {x with pending := flag}) js k u := by
  induction tree with
  | empty => exact .empty
  | @body j y _ _ _ _ _ at_ _ _ inside tail =>
    by_cases same : j = i
    · subst same
      cases Option.some.inj (at_.symm.trans read)
      exact .body (Lowering.put_self read _) inside tail
    exact .body ((Lowering.put_other g same _).trans at_) inside tail
  | row at_ _ _ inside tail => exact .row at_ inside tail
  | rest at_ order _ _ inside tail =>
    exact .rest at_ (children_later List.prefix_rfl List.prefix_rfl order) inside tail

/-- The waiting mark of the copied clause is taken away before the scan. -/
theorem Poised.start {i : graph.Instance} {x : graph.Algorithm} {credit : Nat}
    (ready : Poised g i credit) (read : g.bodies.val[i.val]? = some x) :
    Poised (Lowering.put g i {x with pending := false}) i credit := by
  have size := Lowering.put_length g i {x with pending := false}
  have move : ∀ (j : graph.Instance) y,
      (Lowering.put g i {x with pending := false}).bodies.val[j.val]? = some y →
        ∃ z, g.bodies.val[j.val]? = some z ∧ y.properties = z.properties := by
    intro j y at_
    by_cases same : j = i
    · subst same
      rw [Lowering.put_self read] at at_
      cases Option.some.inj at_
      exact ⟨x,read,rfl⟩
    rw [Lowering.put_other g same] at at_
    exact ⟨y,at_,rfl⟩
  have flags : Unloaded.Flags g (Lowering.put g i {x with pending := false}) := by
    refine ⟨rfl,.refl _,size,?_,?_⟩
    · change Ownership.total Ownership.propertyCount (RustM3.write g.bodies i _).val = _
      rw [RustM3.write_val]
      exact Nat.add_right_cancel
        (Ownership.change_total Ownership.propertyCount read {x with pending := false})
    intro y mem
    change y ∈ (RustM3.write g.bodies i _).val at mem
    rw [RustM3.write_val] at mem
    rcases List.mem_or_eq_of_mem_set mem with old | rfl
    · exact ⟨y,old,y.pending,rfl⟩
    exact ⟨x,List.mem_of_getElem? read,false,rfl⟩
  obtain ⟨stored,access,counted,space,links,slots,k,u,tree,room⟩ := ready
  refine ⟨⟨stored.empty,stored.nested,stored.members.1,?_⟩,
    ⟨flags.edges access.edges,flags.readable access.safe⟩,?_,
    ⟨space.words,space.nodes,space.rows,space.patterns,space.members,by rw [size]; exact space.bodies,
      space.identities⟩,links,⟨?_,slots.arms.imp fun _ hit => ⟨flags.narrow hit.1,hit.2⟩,slots.links⟩,
    k,u,flagged read tree,room⟩
  · intro j y at_ m mem
    obtain ⟨z,get,same⟩ := move j y at_
    rw [same] at mem
    exact stored.members.2 j z get m mem
  · intro j y at_
    obtain ⟨z,get,same⟩ := move j y at_
    rw [same]
    exact counted j z get
  have := slots.cells
  simp only [Host.Storage.cells,size] at this ⊢
  exact this

end RustM4.Configured.SourceEntering
