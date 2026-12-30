import Proofs.M4.DiscoverTable
import Proofs.M4.SourceLoadLiteral

/-! Recover the direct property of an emitted directive. The written
requests restrict which routes the scan can take. The work stack tells
us which contexts actually reach the output vector. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel SourceImage SourceImage.Discovery

namespace SourceDiscoveredHolder

open modules.discover Access.Root
open Loading.ScanProof (Maintains row_frame)

variable {g : graph.Graph} {root i : graph.Instance} {m : graph.Member} {n : graph.Node}
  {key : graph.Name} {a : graph.Algorithm} {s t : Scan} {c : modules.discover.Context}

/-- A request in the written table with a needed parent. -/
private def Asks (g : graph.Graph) (root : graph.Instance) (parent child : Job) : Prop :=
  ∃ r, Written g r ∧ Needed g root r.head ∧ r.head = parent ∧ child ∈ r.below

variable {parent other child : Job}

private theorem Asks.needed (edge : Asks g root parent child) : Needed g root child := by
  obtain ⟨_,src,live,_,hit⟩ := edge
  exact .next src live hit

private theorem separate {r : Record} (one : Single g root) (src : Written g r)
    (live : Needed g root r.head) : Job.body root ∉ r.below ∧ r.below.Nodup := by
  have check := one [r] (List.singleton_sublist.mpr (listed src)) (by simp [live])
  change (Job.body root :: [r].flatMap Record.below).Nodup at check
  simpa using check

/-- Select the two records in table order, then put the requests back
in the order of the two proposed parents. -/
private theorem Asks.unique (left : Asks g root parent child) (one : Single g root)
    (right : Asks g root other child) : parent = other := by
  obtain ⟨r,src,live,rfl,x⟩ := left
  obtain ⟨q,dst,active,rfl,y⟩ := right
  by_contra ne
  have pair : [r,q].Nodup := by simp [show r ≠ q from fun h => ne (congrArg Record.head h)]
  have found : [r,q] ⊆ table g := by
    intro z hit
    simp at hit
    rcases hit with rfl | rfl
    · exact listed src
    exact listed dst
  obtain ⟨rs,perm,part⟩ := pair.subperm found
  have needed : ∀ z ∈ rs, Needed g root z.head := by
    intro z hit
    have mem : z ∈ [r,q] := perm.subset hit
    simp at mem
    rcases mem with rfl | rfl
    · exact live
    exact active
  have unique : ([r,q].flatMap Record.below).Nodup :=
    (perm.flatMap_right Record.below).nodup_iff.mp (List.nodup_cons.mp (one rs part needed)).2
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at unique
  exact (List.nodup_append.mp unique).2.2 _ x _ y rfl

private theorem ordinary (g : graph.Graph) (kind : a.kind ≠ .Family) :
    contents g a = rowJobs g a.opens ++
      (a.properties.val.map (propJob g) ++ rowJobs g a.output) := by
  unfold contents
  split <;> first | contradiction | rfl

private def Owner (g : graph.Graph) (root : graph.Instance) (m : graph.Member) : Prop :=
  ∃ (i : graph.Instance) (a : graph.Algorithm), Needed g root (.body i) ∧
    g.bodies.val[i.val]? = some a ∧ a.kind ≠ .Family ∧ m ∈ a.properties.val

private theorem property (live : Needed g root (.body i)) (get : g.bodies.val[i.val]? = some a)
    (kind : a.kind ≠ .Family) (mem : m ∈ a.properties.val) :
    Asks g root (.body i) (propJob g m) := by
  refine ⟨_,.body get,live,rfl,?_⟩
  change propJob g m ∈ contents g a
  rw [ordinary g kind]
  exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem mem))

private theorem Owner.request (owned : Owner g root m) {b : graph.Instance}
    (dest : propJob g m = .body b) :
    ∃ (i : graph.Instance) (a : graph.Algorithm), g.bodies.val[i.val]? = some a ∧ a.kind ≠ .Family ∧
      m ∈ a.properties.val ∧ Asks g root (.body i) (.body b) := by
  obtain ⟨i,a,live,get,kind,mem⟩ := owned
  exact ⟨i,a,get,kind,mem,dest ▸ property live get kind mem⟩

private theorem Owner.output (owned : Owner g root m) (held : SourceImage.Holds g n m) :
    ∃ (b : graph.Instance) (a : graph.Algorithm), propJob g m = .body b ∧
      g.bodies.val[b.val]? = some a ∧ rowJobs g a.opens = [] ∧ Asks g root (.body b) (.row n) := by
  obtain ⟨p,a,_,opens,rows,member,get,kind,_,_,_,_,first,empty,last,sole⟩ := held
  have dest : propJob g m = .body p.body := by simp [propJob,member]
  obtain ⟨_,_,_,_,_,edge⟩ := owned.request dest
  refine ⟨p.body,a,dest,get,by simp [rowJobs,first,empty],_,.body get,edge.needed,rfl,?_⟩
  change Job.row n ∈ contents g a
  simp [contents,kind,rowJobs,last,sole]

/-- At the same parent, two different property indices cannot request
the holding body, even if they have the same spelling. -/
private theorem property_key {k : graph.Member} (one : Single g root)
    (live : Needed g root (.body i)) (get : g.bodies.val[i.val]? = some a)
    (kind : a.kind ≠ .Family) (mem : k ∈ a.properties.val)
    (owned : Owner g root m) (same : propJob g m = propJob g k) : m = k := by
  obtain ⟨j,b,need,hit,ordinaryBody,seen⟩ := owned
  have left := property need hit ordinaryBody seen
  rw [same] at left
  have eq := Job.body.inj (left.unique one (property live get kind mem))
  subst j
  cases Option.some.inj (get.symm.trans hit)
  have unique : (contents g a).Nodup := (separate one (.body get) live).2
  rw [ordinary g kind] at unique
  have keys := (List.nodup_append.mp (List.nodup_append.mp unique).2.1).1
  exact List.inj_on_of_nodup_map keys seen mem same

/-- The scan uses the very same key and sole output as the emitted call. -/
private theorem tested {f : graph.Node} {args : graph.Rows} {s e s' e'}
    (held : SourceImage.Holds g n m)
    (call : g.nodes.val[n.val]? = some ⟨.Call f args,s,e⟩)
    (read : g.nodes.val[f.val]? = some ⟨.Read key,s',e'⟩) :
    holder g m key = .ok true := by
  obtain ⟨p,a,ps,opens,rows,member,get,kind,tag,bare,items,nilPs,first,empty,last,sole⟩ := held
  have hit : modules.directive g key n = .ok (some args) := by
    simp [modules.directive,(Admit.expr_iff ..).mpr call,(Admit.expr_iff ..).mpr read]
  rw [holder,(Admit.property_iff ..).mpr member,bind_ok,holding,(Admit.body_iff ..).mpr get,bind_ok]
  simp [kind,tag,core.option.Option.is_none,graph.Graph.items,graph.Graph.bundle_items,fetch,
    items,first,core.slice.Slice.is_empty,Slice.length,nilPs,empty,alloc.vec.Vec.is_empty,bare,
    Transport.only_some last sole,hit,core.option.Option.is_some]

/-- A property context can be inherited only by the body's output.
Cursors need the parent row to justify the next operand request. -/
private def Ready (g : graph.Graph) (root : graph.Instance) (key : graph.Name) : Task → Prop
  | .Body i c => Needed g root (.body i) ∧
      ∀ m, Owner g root m → propJob g m = .body i → holder g m key = .ok true →
        c.holder = some m
  | .Row n c => Needed g root (.row n) ∧
      ∀ m, Owner g root m → SourceImage.Holds g n m → holder g m key = .ok true →
        c.holder = some m
  | .Children n _ _ => Needed g root (.row n)

private def Reported (g : graph.Graph) (root : graph.Instance) (key : graph.Name)
    (xs : alloc.vec.Vec Load) : Prop :=
  ∀ x ∈ xs.val, ∀ m, Owner g root m → SourceImage.Holds g x.node m →
    holder g m key = .ok true → x.holder = some m

private def Traced (g : graph.Graph) (root : graph.Instance) (key : graph.Name) (s : Scan) : Prop :=
  s.directive = key ∧ Reported g root key s.sites ∧ HoldsCells (Ready g root key) s.work

private theorem enqueue {task work} (ok : Traced g root key s) (ready : Ready g root key task)
    (push : walk.Pending.push s.work task = .ok work) : Traced g root key {s with work} :=
  ⟨ok.1,ok.2.1,ok.2.2.push ready push⟩

private theorem start_ready (one : Single g root) : Ready g root key (.Body root c) := by
  refine ⟨.start,?_⟩
  intro m owned dest _
  obtain ⟨_,_,_,_,_,_,src,live,_,hit⟩ := owned.request dest
  exact ((separate one src live).1 hit).elim

private theorem properties (one : Single g root) (live : Needed g root (.body i))
    (get : g.bodies.val[i.val]? = some a) (kind : a.kind ≠ .Family) :
    ∀ x j, Maintains (Traced g root key) x (Scan.properties_loop x g c a.properties j) := by
  apply Scan.properties_loop.fixpoint_induct g c a.properties
    (motive := fun loop => ∀ x j, Maintains (Traced g root key) x (loop x j))
  · frame_admissible
  intro loop ih x j y run ok
  dsimp only at run
  split at run
  · obtain ⟨k,_,run⟩ := returned run
    rw [fetch,RustM2.deref_val,bind_ok] at run
    cases read : a.properties.val[k.val]? with
    | none =>
      rw [read] at run
      exact ih x k y run ok
    | some m =>
      rw [read] at run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨flag,test,run⟩ := returned run
      obtain ⟨next,choice,run⟩ := returned run
      obtain ⟨p,member,run⟩ := returned run
      obtain ⟨_,push,run⟩ := returned run
      have mem := List.mem_of_getElem? read
      have dest : propJob g m = .body p.body := by
        simp [propJob,(Admit.property_iff ..).mp member]
      have edge := property live get kind mem
      rw [dest] at edge
      refine ih _ k y run (enqueue (task := .Body p.body next) ok ⟨edge.needed,?_⟩ push)
      intro u owned via success
      have eq := property_key one live get kind mem owned (via.trans dest.symm)
      subst u
      rw [ok.1,success] at test
      cases Result.ok_injective test
      cases Result.ok_injective choice
      rfl
  cases Result.ok_injective run
  exact ok

private theorem clauses (one : Single g root) (live : Needed g root (.body i))
    (get : g.bodies.val[i.val]? = some a) (kind : a.kind = .Family) :
    ∀ x j, Maintains (Traced g root key) x (Scan.clauses_loop x c a.arms j) := by
  apply Scan.clauses_loop.fixpoint_induct c a.arms
    (motive := fun loop => ∀ x j, Maintains (Traced g root key) x (loop x j))
  · frame_admissible
  intro loop ih x j y run ok
  dsimp only at run
  split at run
  · obtain ⟨k,_,run⟩ := returned run
    rw [fetch,RustM2.deref_val,bind_ok] at run
    cases read : a.arms.val[k.val]? with
    | none =>
      rw [read] at run
      exact ih x k y run ok
    | some arm =>
      rw [read] at run
      obtain ⟨d,_,run⟩ := returned run
      obtain ⟨⟨picked,branch⟩,pick,run⟩ := returned run
      have same : arm = picked := by
        cases mark : d.branch <;> simp [mark,core.option.Option.is_none] at pick <;> exact pick.1
      subst picked
      obtain ⟨_,push,tail⟩ := returned run
      have edge : Asks g root (.body i) (.body arm.body) := by
        refine ⟨_,.body get,live,rfl,?_⟩
        change Job.body arm.body ∈ contents g a
        simp only [contents,kind]
        exact List.mem_append_right _
          (List.mem_map_of_mem (f := armJob) (List.mem_of_getElem? read))
      refine ih _ k y tail
        (enqueue (task := .Body arm.body {d with branch}) ok ⟨edge.needed,?_⟩ push)
      intro m owned dest _
      obtain ⟨j,b,atBody,ordinaryBody,_,other⟩ := owned.request dest
      have eq := Job.body.inj (edge.unique one other)
      subst j
      cases Option.some.inj (get.symm.trans atBody)
      exact (ordinaryBody kind).elim
  cases Result.ok_injective run
  exact ok

private theorem rows {r : graph.Rows} (ok : Traced g root key s)
    (inside : r.val < g.rows.val.length)
    (valid : ∀ n, Job.row n ∈ rowJobs g r → Ready g root key (.Row n c))
    (run : Scan.rows s g r c = .ok t) : Traced g root key t := by
  obtain ⟨v,get⟩ := Configured.Absent.element inside
  have access : graph.Graph.bundle_items g r = .ok (alloc.vec.Vec.deref v) := by
    simp [graph.Graph.bundle_items,fetch,get]
  rw [Scan.rows,access,bind_ok] at run
  refine row_frame (P := Traced g root key) ?_ _ _ _ run ok
  intro n mem x w prior push
  have hit : n ∈ v.val := by simpa using mem
  exact enqueue (task := .Row n c) prior (valid n (by simp [rowJobs,get,hit])) push

private theorem body (edges : Ownership.Edges g) (one : Single g root)
    (ok : Traced g root key s) (ready : Ready g root key (.Body i c))
    (run : Scan.body s g i c = .ok t) : Traced g root key t := by
  unfold Scan.body at run
  obtain ⟨a,read,run⟩ := returned run
  obtain ⟨family,check,run⟩ := returned run
  obtain ⟨x,visit,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  have get := (Admit.body_iff ..).mp read
  obtain ⟨opens,output,_⟩ := edges.entries a (List.mem_of_getElem? get)
  have beforeOpens : Traced g root key x := by
    cases family with
    | true =>
      have kind : a.kind = .Family := by cases k : a.kind <;> simp [k] at check ⊢
      rw [Scan.clauses,read,bind_ok] at visit
      exact clauses one ready.1 get kind _ _ _ visit ok
    | false =>
      have kind : a.kind ≠ .Family := by intro eq; simp [eq] at check
      obtain ⟨d,below,visit⟩ := returned visit
      obtain ⟨_,outputs,members⟩ := returned visit
      rw [Scan.properties,read,bind_ok] at members
      refine properties one ready.1 get kind _ _ _ members (rows ok output ?_ outputs)
      intro n mem
      have edge : Asks g root (.body i) (.row n) := by
        refine ⟨_,.body get,ready.1,rfl,?_⟩
        change Job.row n ∈ contents g a
        rw [ordinary g kind]
        exact List.mem_append_right _ (List.mem_append_right _ mem)
      refine ⟨edge.needed,?_⟩
      intro m owned held test
      obtain ⟨b,_,dest,_,_,other⟩ := owned.output held
      have eq := Job.body.inj (edge.unique one other)
      subst b
      simp [modules.discover.Context.below,lift] at below
      subst d
      exact ready.2 m owned dest test
  refine rows beforeOpens opens ?_ run
  intro n mem
  have edge : Asks g root (.body i) (.row n) :=
    ⟨_,.body get,ready.1,rfl,List.mem_append_left _ mem⟩
  refine ⟨edge.needed,?_⟩
  intro m owned held _
  obtain ⟨b,_,_,atBody,empty,other⟩ := owned.output held
  have eq := Job.body.inj (edge.unique one other)
  subst b
  cases Option.some.inj (get.symm.trans atBody)
  rw [empty] at mem
  contradiction

private theorem row (one : Single g root) (ok : Traced g root key s)
    (ready : Ready g root key (.Row n c)) (run : Scan.row s g n c = .ok t) :
    Traced g root key t := by
  unfold Scan.row at run
  obtain ⟨e,expr,run⟩ := returned run
  obtain ⟨args,_,run⟩ := returned run
  cases args with
  | none =>
    cases term : e.term <;> rw [term] at run
    case Block b =>
      obtain ⟨d,_,run⟩ := returned run
      obtain ⟨_,push,run⟩ := returned run
      cases Result.ok_injective run
      have order : Ownership.children g e.term = some [] := by rw [term]; rfl
      have edge : Asks g root (.row n) (.body b) := by
        refine ⟨_,.row ((Admit.expr_iff ..).mp expr) order,?_,?_,?_⟩
        · rw [term]; exact ready.1
        · rw [term]; rfl
        · rw [term]; exact List.mem_singleton_self _
      refine enqueue (task := .Body b d) ok ⟨edge.needed,?_⟩ push
      intro m owned dest _
      obtain ⟨_,_,_,_,_,other⟩ := owned.request dest
      cases edge.unique one other
    all_goals
      obtain ⟨_,push,run⟩ := returned run
      cases Result.ok_injective run
      exact enqueue (task := .Children n c 0#usize) ok ready.1 push
  | some =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨v,push,run⟩ := returned run
    cases Result.ok_injective run
    refine ⟨ok.1,?_,ok.2.2⟩
    intro x mem
    change x ∈ v.val at mem
    rw [appended push,List.mem_append,List.mem_singleton] at mem
    rcases mem with old | rfl
    · exact ok.2.1 x old
    exact ready.2

/-- Only operands that the cursor actually pushes require a request.
The stored fallback of a dot has no such edge. -/
private theorem operand {e : graph.Expression} {k next pos}
    (safe : Configured.Absent.Readable g) (live : Needed g root (.row n))
    (get : g.nodes.val[n.val]? = some e)
    (found : walk.child g e.term k = .ok (some (next,pos))) (visit : pos ≠ .Fallback) :
    Asks g root (.row n) (.row next) := by
  obtain ⟨es,order,_⟩ := safe.terms e (List.mem_of_getElem? get)
  obtain ⟨_,call,atIndex⟩ := Ownership.child_order order k
  cases Result.ok_injective (call.symm.trans found)
  have seen : Ownership.address (next,pos) ∈ es := List.mem_of_getElem? atIndex.symm
  have shape : expression n es e.term = ⟨.row n,es.flatMap target,es.length + 2⟩ := by
    cases eq : e.term
    case Block =>
      simp [Ownership.children,eq] at order
      subst es
      contradiction
    all_goals rfl
  have src := Written.row get order
  rw [shape] at src
  refine ⟨_,src,live,rfl,List.mem_flatMap.mpr ⟨_,seen,?_⟩⟩
  cases pos <;> first | contradiction | exact List.mem_singleton_self _

private theorem step {task : Task} (edges : Ownership.Edges g)
    (safe : Configured.Absent.Readable g) (one : Single g root)
    (ok : Traced g root key s) (ready : Ready g root key task)
    (run : Scan.step s g task = .ok t) : Traced g root key t := by
  unfold Scan.step at run
  cases task with
  | Body => exact body edges one ok ready run
  | Row => exact row one ok ready run
  | Children n c k =>
    obtain ⟨_,expr,run⟩ := returned run
    obtain ⟨child,found,run⟩ := returned run
    cases child with
    | none => cases Result.ok_injective run; exact ok
    | some pair =>
      obtain ⟨next,pos⟩ := pair
      obtain ⟨j,_,run⟩ := returned run
      obtain ⟨p,push,run⟩ := returned run
      have more := enqueue (task := .Children n c j) ok ready push
      obtain ⟨fallback,check,run⟩ := returned run
      cases fallback with
      | true => cases Result.ok_injective run; exact more
      | false =>
        have visit : pos ≠ .Fallback := by intro eq; simp [eq] at check
        obtain ⟨d,_,run⟩ := returned run
        obtain ⟨_,add,run⟩ := returned run
        cases Result.ok_injective run
        have edge := operand safe (n := n) ready ((Admit.expr_iff ..).mp expr) found visit
        refine enqueue (s := {s with work := p}) (task := .Row next d) more ⟨edge.needed,?_⟩ add
        intro m owned held _
        obtain ⟨_,_,_,_,_,other⟩ := owned.output held
        cases edge.unique one other

private theorem walkSites (edges : Ownership.Edges g) (safe : Configured.Absent.Readable g)
    (one : Single g root) :
    ∀ x, Traced g root key x → Returns (Reported g root key) (sites_loop g x) := by
  apply sites_loop.fixpoint_induct g
    (motive := fun loop => ∀ x, Traced g root key x → Returns (Reported g root key) (loop x))
  · frame_admissible
  intro loop ih x ok xs run
  dsimp only at run
  obtain ⟨⟨task,w⟩,pop,run⟩ := returned run
  cases task with
  | none => cases Result.ok_injective run; exact ok.2.1
  | some task =>
    obtain ⟨y,visit,run⟩ := returned run
    obtain ⟨ready,rest⟩ := ok.2.2.pop pop
    have tail : Traced g root key {x with work := w} := ⟨ok.1,ok.2.1,rest⟩
    exact ih y (step edges safe one tail ready visit) xs run

private theorem reported {start : Start} {xs : alloc.vec.Vec Load}
    (edges : Ownership.Edges g) (safe : Configured.Absent.Readable g)
    (one : Single g start.body) (scan : sites g key start = .ok xs) :
    Reported g start.body key xs := by
  unfold sites at scan
  obtain ⟨p,empty,scan⟩ := returned scan
  obtain ⟨w,push,scan⟩ := returned scan
  refine walkSites (key := key) edges safe one ⟨w,key,alloc.vec.Vec.new _⟩ ?_ xs scan
  refine ⟨rfl,by simp [Reported,alloc.vec.Vec.new],?_⟩
  have fresh : HoldsCells (Ready g start.body key) p := by
    simp [walk.Pending.new] at empty
    subst p
    simp [HoldsCells]
  refine fresh.push ?_ push
  exact start_ready one

end SourceDiscoveredHolder

/-- A static directive emitted for a direct property carries that
property's physical member index, including inside a waiting clause. -/
theorem source_discovered_holder
    {g : graph.Graph} {key : graph.Name} {start : modules.discover.Start}
    {xs : alloc.vec.Vec modules.discover.Load}
    (edges : Ownership.Edges g) (safe : Configured.Absent.Readable g)
    (single : Single g start.body)
    (scan : modules.discover.sites g key start = .ok xs) :
    ∀ x ∈ xs.val, ∀ url, x.form = .Static url →
      ∀ m, SourceImage.Holds g x.node m →
        ∀ (i : graph.Instance) a, Needed g start.body (.body i) →
          g.bodies.val[i.val]? = some a → a.kind ≠ .Family →
          m ∈ a.properties.val → x.holder = some m := by
  intro x mem url fixed m held i a live get kind seen
  obtain ⟨_,_,_,_,_,_,_,_,_,_,call,read,_⟩ := source_static_call scan x mem url fixed
  exact SourceDiscoveredHolder.reported edges safe single scan x mem m
    ⟨i,a,live,get,kind,seen⟩ held (SourceDiscoveredHolder.tested held call read)

end RustM4.SourceAdmission
