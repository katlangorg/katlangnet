import Proofs.M4.SourceEnteringResult
import Proofs.M4.SourceLoadReachable
import Proofs.M4.DeferredSites

/-! One scan reads one document, and there each expression and each body has one holder. So
the text of a clause is a part of its own: a load without a tag lies in no clause at all, and
the tree of the document holds the tree of each of its clauses. -/

namespace RustM4.Configured.SourceEntering

open Aeneas Aeneas.Std Result katlang_kernel
open SourceAdmission SourceImage SourceImage.Discovery modules.discover
open Access.Root
open Loading.ScanProof (Maintains row_frame member_frame sibling)

/-- A clause of a family that the scan from `root` meets. -/
def ClauseOf (g : graph.Graph) (root i : graph.Instance) : Prop :=
  ∃ (f : graph.Instance) (a : graph.Algorithm), Needed g root (.body f) ∧
    g.bodies.val[f.val]? = some a ∧ a.kind = .Family ∧ ∃ arm ∈ a.arms.val, arm.body = i

/-- A job of the scan with its tag. Without a tag it lies in no clause. -/
def Under (g : graph.Graph) (root : graph.Instance) (tag : Option modules.discover.Waiting)
    (j : Job) : Prop :=
  Needed g root j ∧ match tag with
    | none => ∀ i, ClauseOf g root i → ¬Needed g i j
    | some w => ClauseOf g root w.body

variable {g h : graph.Graph} {root i : graph.Instance} {p q c : Job} {n : graph.Node}
  {js : List Job} {k u : Nat}

/-- A request of a needed record. -/
private def Asks (g : graph.Graph) (root : graph.Instance) (p c : Job) : Prop :=
  ∃ r, Written g r ∧ Needed g root r.head ∧ r.head = p ∧ c ∈ r.below

private theorem Asks.unique (left : Asks g root p c) (one : Single g root)
    (right : Asks g root q c) : p = q := by
  obtain ⟨r,src,live,rfl,x⟩ := left
  obtain ⟨s,dst,active,rfl,y⟩ := right
  by_contra ne
  have pair : [r,s].Nodup := by simp [show r ≠ s from fun h => ne (congrArg Record.head h)]
  have found : [r,s] ⊆ table g := by
    intro z hit
    simp at hit
    rcases hit with rfl | rfl
    · exact listed src
    exact listed dst
  obtain ⟨rs,perm,part⟩ := pair.subperm found
  have needed : ∀ z ∈ rs, Needed g root z.head := by
    intro z hit
    have mem : z ∈ [r,s] := perm.subset hit
    simp at mem
    rcases mem with rfl | rfl
    · exact live
    exact active
  have unique : ([r,s].flatMap Record.below).Nodup :=
    (perm.flatMap_right Record.below).nodup_iff.mp (List.nodup_cons.mp (one rs part needed)).2
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at unique
  exact (List.nodup_append.mp unique).2.2 _ x _ y rfl

private theorem unasked (one : Single g root) : ¬Asks g root p (.body root) := by
  rintro ⟨r,src,live,_,hit⟩
  have check := one [r] (List.singleton_sublist.mpr (listed src)) (by simpa using live)
  change (Job.body root :: [r].flatMap Record.below).Nodup at check
  exact (List.nodup_cons.mp check).1 (by simpa using hit)

/-- What lies below a needed body is needed. -/
theorem needed_within (live : Needed g root (.body i)) (below : Needed g i c) :
    Needed g root c := by
  induction below with
  | start => exact live
  | next src _ hit ih => exact .next src ih hit

private theorem ClauseOf.asks (clause : ClauseOf g root i) : ∃ (f : graph.Instance) (a : graph.Algorithm),
    g.bodies.val[f.val]? = some a ∧ a.kind = .Family ∧ Asks g root (.body f) (.body i) := by
  obtain ⟨f,a,live,read,kind,arm,mem,rfl⟩ := clause
  refine ⟨f,a,read,kind,_,.body read,live,rfl,?_⟩
  change _ ∈ contents g a
  rw [contents,kind]
  exact List.mem_append_right _ (List.mem_map.mpr ⟨arm,mem,rfl⟩)

theorem ClauseOf.needed (clause : ClauseOf g root i) : Needed g root (.body i) := by
  obtain ⟨_,_,_,_,_,src,live,_,hit⟩ := clause.asks
  exact .next src live hit

/-- No clause leads back to the root of the scan. -/
theorem ClauseOf.apart (one : Single g root) (clause : ClauseOf g root i) :
    ¬Needed g i (.body root) := by
  intro below
  generalize eq : Job.body root = j at below
  cases below with
  | start =>
    obtain ⟨_,_,_,_,edge⟩ := clause.asks
    rw [← eq] at edge
    exact unasked one edge
  | next src live hit =>
    rw [← eq] at hit
    exact unasked one ⟨_,src,needed_within clause.needed live,rfl,hit⟩

private theorem Under.start (one : Single g root) : Under g root none (.body root) :=
  ⟨.start,fun _ clause => clause.apart one⟩

/-- Only the step from a family to its clause needs a tag. -/
private theorem Under.below {tag} (one : Single g root) (prior : Under g root tag p)
    (edge : Asks g root p c)
    (free : ∀ (f : graph.Instance) (a : graph.Algorithm), p = .body f → g.bodies.val[f.val]? = some a →
      a.kind = .Family → ∀ i, c ≠ .body i) : Under g root tag c := by
  have live : Needed g root c := by
    obtain ⟨_,src,here,_,hit⟩ := edge
    exact .next src here hit
  refine ⟨live,?_⟩
  cases tag with
  | some => exact prior.2
  | none =>
    intro i clause below
    cases below with
    | start =>
      obtain ⟨f,a,read,kind,asked⟩ := clause.asks
      exact free f a (edge.unique one asked) read kind i rfl
    | next src above hit =>
      have same := edge.unique one ⟨_,src,needed_within clause.needed above,rfl,hit⟩
      rw [← same] at above
      exact prior.2 i clause above

private def Ready (g : graph.Graph) (root : graph.Instance) : Task → Prop
  | .Body b c => Under g root c.branch (.body b)
  | .Row n c | .Children n c _ => Under g root c.branch (.row n)

private def Found (g : graph.Graph) (root : graph.Instance) (xs : alloc.vec.Vec Load) : Prop :=
  ∀ x ∈ xs.val, Under g root x.branch (.row x.node)

private def Traced (g : graph.Graph) (root : graph.Instance) (s : Scan) : Prop :=
  Found g root s.sites ∧ HoldsCells (Ready g root) s.work

variable {s t : Scan} {d : modules.discover.Context}

private theorem enqueue {task work} (ok : Traced g root s) (here : Ready g root task)
    (push : walk.Pending.push s.work task = .ok work) : Traced g root {s with work := work} :=
  ⟨ok.1,ok.2.push here push⟩

private theorem rows {r : graph.Rows} (inside : r.val < g.rows.val.length)
    (need : ∀ j ∈ rowJobs g r, Under g root d.branch j) (ok : Traced g root s)
    (run : Scan.rows s g r d = .ok t) : Traced g root t := by
  obtain ⟨v,get⟩ := Absent.element inside
  obtain ⟨xs,read,same⟩ := Ownership.source_rows (g := g) (id := r) (xs := v.val) ⟨v,get,rfl⟩
  rw [Scan.rows,read,bind_ok] at run
  refine row_frame (P := Traced g root) ?_ _ _ _ run ok
  intro m hit x w prior push
  refine enqueue (task := .Row m d) prior (need (.row m) ?_) push
  rw [same] at hit
  simp only [rowJobs,get,Option.map_some,Option.getD_some]
  exact List.mem_map.mpr ⟨m,hit,rfl⟩

private theorem clauses {a : graph.Algorithm} (need : ∀ arm ∈ a.arms.val, ClauseOf g root arm.body)
    (outer : ∀ w, d.branch = some w → ClauseOf g root w.body) :
    ∀ x i, Maintains (Traced g root) x (Scan.clauses_loop x d a.arms i) := by
  apply Scan.clauses_loop.fixpoint_induct d a.arms
    (motive := fun loop => ∀ x i, Maintains (Traced g root) x (loop x i))
  · frame_admissible
  intro loop ih x i y run ok
  dsimp only at run
  split at run
  · obtain ⟨j,_,run⟩ := returned run
    rw [RustM4.fetch,RustM2.deref_val,bind_ok] at run
    cases read : a.arms.val[j.val]? with
    | none =>
      rw [read] at run
      exact ih x j y run ok
    | some arm =>
      rw [read] at run
      obtain ⟨e,lower,run⟩ := returned run
      obtain ⟨⟨next,branch⟩,pick,run⟩ := returned run
      have hit := need arm (List.mem_of_getElem? read)
      have parent := sibling lower
      have chosen : arm = next ∧ ∃ w, branch = some w ∧ ClauseOf g root w.body := by
        cases tag : e.branch <;> simp [tag,core.option.Option.is_none] at pick
        · obtain ⟨rfl,rfl⟩ := pick
          exact ⟨rfl,_,rfl,hit⟩
        obtain ⟨rfl,rfl⟩ := pick
        exact ⟨rfl,_,rfl,outer _ (parent.trans tag)⟩
      obtain ⟨rfl,w,rfl,known⟩ := chosen
      obtain ⟨_,push,run⟩ := returned run
      exact ih _ j y run
        (enqueue (task := .Body arm.body {e with branch := some w}) ok ⟨hit.needed,known⟩ push)
  cases Result.ok_injective run
  exact ok

private theorem body {b : graph.Instance} (one : Single g root) (edges : Ownership.Edges g)
    (ok : Traced g root s) (here : Under g root d.branch (.body b))
    (run : Scan.body s g b d = .ok t) : Traced g root t := by
  unfold Scan.body at run
  obtain ⟨a,get,run⟩ := returned run
  have read := (Admit.body_iff ..).mp get
  obtain ⟨opens,output,_⟩ := edges.entries a (List.mem_of_getElem? read)
  have asks : ∀ j ∈ contents g a, Asks g root (.body b) j :=
    fun _ mem => ⟨_,.body read,here.1,rfl,mem⟩
  obtain ⟨family,decided,run⟩ := returned run
  obtain ⟨x,visit,run⟩ := returned run
  obtain ⟨e,lower,run⟩ := returned run
  have beforeOpens : Traced g root x := by
    cases family
    · have other : a.kind ≠ .Family := by intro eq; simp [eq] at decided
      have ordinary : contents g a = rowJobs g a.opens ++
          (a.properties.val.map (propJob g) ++ rowJobs g a.output) := by
        cases k : a.kind <;> simp [contents,k] at decided ⊢
      have all : ∀ j ∈ contents g a, Under g root d.branch j := fun j mem =>
        here.below one (asks j mem) fun f c eq again kind => by
          cases eq
          cases Option.some.inj (read.symm.trans again)
          exact (other kind).elim
      rw [ordinary] at all
      rw [ite_eq_right Bool.false_ne_true] at visit
      obtain ⟨v,below,visit⟩ := returned visit
      obtain ⟨_,outputs,properties⟩ := returned visit
      have same : d.branch = v.branch := by
        simp [modules.discover.Context.below,lift] at below
        subst v
        rfl
      have seen := rows output (d := v) (fun j mem => by
        rw [← same]
        exact all j (List.mem_append_right _ (List.mem_append_right _ mem))) ok outputs
      rw [Scan.properties,get,bind_ok] at properties
      refine member_frame (P := Traced g root) ?_ _ _ _ properties seen
      intro m p hit member ctx inherited y w prior push
      refine enqueue (task := .Body p.body ctx) prior ?_ push
      change Under g root ctx.branch _
      rw [← inherited]
      refine all _ (List.mem_append_right _ (List.mem_append_left _
        (List.mem_map.mpr ⟨m,hit,?_⟩)))
      simp [propJob,member]
    have kind : a.kind = .Family := by cases k : a.kind <;> simp [k] at decided ⊢
    rw [ite_eq_left rfl,Scan.clauses,get,bind_ok] at visit
    refine clauses (fun arm hit => ⟨b,a,here.1,read,kind,arm,hit,rfl⟩) ?_ _ _ _ visit ok
    intro w tag
    have place := here.2
    rw [tag] at place
    exact place
  refine rows opens (d := e) (fun j mem => ?_) beforeOpens run
  rw [← sibling lower]
  refine here.below one (asks j (List.mem_append_left _ mem)) fun _ _ _ _ _ i eq => ?_
  unfold rowJobs at mem
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
  cases eq

private theorem row (one : Single g root) (ok : Traced g root s)
    (here : Under g root d.branch (.row n)) (run : Scan.row s g n d = .ok t) :
    Traced g root t := by
  unfold Scan.row at run
  obtain ⟨e,get,run⟩ := returned run
  have read := (Admit.expr_iff ..).mp get
  obtain ⟨args,_,run⟩ := returned run
  cases args with
  | none =>
    have cursor : (do
        let p ← walk.Pending.push s.work (.Children n d 0#usize)
        .ok {s with work := p}) = .ok t → Traced g root t := by
      intro call
      obtain ⟨_,push,call⟩ := returned call
      cases Result.ok_injective call
      exact enqueue (task := .Children n d 0#usize) ok here push
    cases term : e.term <;> rw [term] at run
    case Block b =>
      obtain ⟨v,lower,run⟩ := returned run
      obtain ⟨_,push,run⟩ := returned run
      cases Result.ok_injective run
      have item := Written.row read (es := []) (by rw [term]; rfl)
      rw [term] at item
      refine enqueue (task := .Body b v) ok ?_ push
      change Under g root v.branch _
      rw [← sibling lower]
      exact here.below one ⟨_,item,here.1,rfl,List.mem_cons_self⟩ fun _ _ eq => by cases eq
    all_goals exact cursor run
  | some =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨v,push,run⟩ := returned run
    cases Result.ok_injective run
    refine ⟨?_,ok.2⟩
    intro x mem
    change x ∈ v.val at mem
    rw [appended push,List.mem_append,List.mem_singleton] at mem
    rcases mem with old | rfl
    · exact ok.1 x old
    exact here

private theorem operand {e i m pos} (one : Single g root) (safe : Absent.Readable g)
    (here : Under g root d.branch (.row n)) (read : g.nodes.val[n.val]? = some e)
    (get : walk.child g e.term i = .ok (some (m,pos))) (written : pos ≠ .Fallback) :
    Under g root d.branch (.row m) := by
  obtain ⟨es,order,_⟩ := safe.terms e (List.mem_of_getElem? read)
  obtain ⟨_,call,atI⟩ := Ownership.child_order order i
  cases Result.ok_injective (call.symm.trans get)
  have entry := Written.row read order
  have shape : expression n es e.term = ⟨.row n,es.flatMap target,es.length + 2⟩ := by
    cases term : e.term
    case Block => rw [term,walk.child] at get; cases Result.ok_injective get
    all_goals rfl
  rw [shape] at entry
  have hit : Ownership.address (m,pos) ∈ es := List.mem_of_getElem? atI.symm
  refine here.below one ⟨_,entry,here.1,rfl,List.mem_flatMap.mpr ⟨_,hit,?_⟩⟩
    fun _ _ eq => by cases eq
  cases pos <;> first | contradiction | exact List.mem_cons_self

private theorem visit {task : Task} (one : Single g root) (edges : Ownership.Edges g)
    (safe : Absent.Readable g) (ok : Traced g root s) (next : Ready g root task)
    (run : Scan.step s g task = .ok t) : Traced g root t := by
  unfold Scan.step at run
  cases task with
  | Body => exact body one edges ok next run
  | Row => exact row one ok next run
  | Children n c i =>
    obtain ⟨e,read,run⟩ := returned run
    obtain ⟨child,get,run⟩ := returned run
    cases child with
    | none => cases Result.ok_injective run; exact ok
    | some pair =>
      obtain ⟨m,pos⟩ := pair
      obtain ⟨j,_,run⟩ := returned run
      obtain ⟨p,push,run⟩ := returned run
      have more := enqueue (task := .Children n c j) ok next push
      obtain ⟨fallback,tag,run⟩ := returned run
      cases fallback
      · have written : pos ≠ .Fallback := fun eq => by rw [eq] at tag; cases Result.ok_injective tag
        rw [ite_eq_right Bool.false_ne_true] at run
        obtain ⟨d,sub,run⟩ := returned run
        obtain ⟨_,add,run⟩ := returned run
        cases Result.ok_injective run
        have hit := operand one safe next ((Admit.expr_iff ..).mp read) get written
        refine enqueue (s := {s with work := p}) (task := .Row m d) more ?_ add
        change Under g root d.branch _
        rw [Loading.ScanProof.nested sub]
        exact hit
      rw [ite_eq_left rfl] at run
      cases Result.ok_injective run
      exact more

private theorem walked (one : Single g root) (edges : Ownership.Edges g) (safe : Absent.Readable g) :
    ∀ x, Traced g root x → Returns (Found g root) (sites_loop g x) := by
  apply sites_loop.fixpoint_induct g
    (motive := fun loop => ∀ x, Traced g root x → Returns (Found g root) (loop x))
  · frame_admissible
  intro loop ih x ok xs run
  dsimp only at run
  obtain ⟨⟨task,w⟩,pop,run⟩ := returned run
  cases task with
  | none => cases Result.ok_injective run; exact ok.1
  | some task =>
    obtain ⟨y,step,run⟩ := returned run
    obtain ⟨inside,rest⟩ := ok.2.pop pop
    exact ih y (visit (s := {x with work := w}) one edges safe ⟨ok.1,rest⟩ inside step) xs run

/-- A tag names a clause that the scan has met. A load without one lies in no clause. -/
theorem region_sites {base : graph.Graph} {key : graph.Name} {start : modules.discover.Start}
    {xs : alloc.vec.Vec Load} (part : Region base g start.body)
    (scan : modules.discover.sites g key start = .ok xs) :
    ∀ x ∈ xs.val, Under g start.body x.branch (.row x.node) := by
  unfold sites at scan
  obtain ⟨p,empty,scan⟩ := returned scan
  obtain ⟨_,push,scan⟩ := returned scan
  refine walked part.single part.edges part.readable _ ?_ xs scan
  refine ⟨by simp [Found,alloc.vec.Vec.new],?_⟩
  have fresh : HoldsCells (Ready g start.body) p := by
    simp [walk.Pending.new] at empty
    subst p
    simp [HoldsCells]
  refine fresh.push ?_ push
  exact Under.start part.single

end RustM4.Configured.SourceEntering
