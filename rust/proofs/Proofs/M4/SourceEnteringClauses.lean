import Proofs.M4.SourceEnteringGroves
import Proofs.M4.SourceEnteringCopied
import Proofs.M4.SourceEnteringArms
import Proofs.M4.SourcePreludeBranches
import Proofs.M4.SourceChildAddress

/-! The text of each waiting clause is a tree without modules. A tag names a clause of the
document that was just scanned, and no load without a tag lies in it. Only such a load, or
the return of a finished file to such a load, changes an edge. So a clause that waits, or that
a visit will mark, stays as its document wrote it. -/

namespace RustM4.Configured.SourceEntering

open Aeneas Aeneas.Std Result katlang_kernel
open SourceAdmission SourceAdmission.SourceBranches
open SourceImage SourceImage.Imported SourceImage.Discovery
open modules.acquire hiding Step

variable {g h v : graph.Graph} {root i id : graph.Instance} {n node : graph.Node}
  {l k : Loader} {o : Origin} {r out : reports.Reports} {units ids : List graph.Unit}
  {todo tasks : List modules.acquire.Step} {x : modules.acquire.Step}

private theorem children_same (rows : h.rows = g.rows) (links : h.links = g.links)
    (t : graph.Term) : Ownership.children h t = Ownership.children g t := by
  cases t
  case Dot _ _ _ args _ => cases args <;> simp [Ownership.children,rows]
  all_goals simp [Ownership.children,rows,links]

private theorem children_kept (stay : Preserved g h) (t : graph.Term) {es : List Ownership.Address}
    (read : Ownership.children g t = some es) : Ownership.children h t = some es := by
  have rows := stay.2.2.2.2.1
  have links := stay.2.2.2.1
  cases t
  case Capture | List | Call | Select =>
    obtain ⟨_,at_,rfl⟩ := Option.map_eq_some_iff.mp read
    exact Option.map_eq_some_iff.mpr ⟨_,rows _ _ at_,rfl⟩
  case Dot _ _ _ args _ =>
    cases args
    · exact read
    obtain ⟨_,at_,rfl⟩ := Option.map_eq_some_iff.mp read
    exact Option.map_eq_some_iff.mpr ⟨_,rows _ _ at_,rfl⟩
  case Comparison =>
    obtain ⟨_,at_,rfl⟩ := Option.map_eq_some_iff.mp read
    exact Option.map_eq_some_iff.mpr ⟨_,links _ _ at_,rfl⟩
  all_goals exact read

/-- Longer tables change no stored record. -/
private theorem Calm.grow (stay : Preserved g h) (safe : Absent.Readable g) : Calm g h i := by
  have rows := stay.2.2.2.2.1
  have same : ∀ r : graph.Rows, r.val < g.rows.val.length → rowJobs h r = rowJobs g r := by
    intro r low
    have get := List.getElem?_eq_getElem low
    simp only [rowJobs,get,rows _ _ get]
  refine ⟨fun n e _ read => stay.1 _ _ read,
    fun b a _ read => ⟨a,stay.2.2.1 _ _ read,rfl,?_⟩,fun t es read => children_kept stay t read⟩
  have mem := List.mem_of_getElem? read
  have fields : a.properties.val.map (propJob h) = a.properties.val.map (propJob g) := by
    refine List.map_congr_left fun m hit => ?_
    have get := List.getElem?_eq_getElem (safe.properties a mem m hit)
    simp only [propJob,get,stay.2.1 _ _ get]
  unfold Discovery.contents
  rw [same _ (safe.opens a mem),same _ (safe.outputs a mem),fields]

private theorem Calm.words (names : graph.Names) : Calm g {g with names} i :=
  ⟨fun _ _ _ read => read,fun _ a _ read => ⟨a,read,rfl,rfl⟩,
    fun t _ read => (children_same rfl rfl t).trans read⟩

/-- A mark changes no edge. The mark of a module stands outside of the clause. -/
private theorem Calm.marked {unit} (calm : Calm g h i) (edit : SourceImage.Marked h v id unit)
    (free : unit = none ∨ ¬Needed g i (.body id)) : Calm g v i := by
  obtain ⟨a,bs,read,rfl,set⟩ := edit
  refine ⟨calm.nodes,fun b c live at_ => ?_,
    fun t es order => (children_same rfl rfl t).trans (calm.kids t es order)⟩
  obtain ⟨z,place,module,same⟩ := calm.bodies b c live at_
  by_cases eq : b = id
  · subst eq
    cases Option.some.inj (place.symm.trans read)
    cases unit with
    | some => exact (free.resolve_left nofun live).elim
    | none =>
      refine ⟨{a with pending := true},?_,module,same⟩
      change bs.val[b.val]? = _
      rw [set,List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).choose]
  refine ⟨z,?_,module,same⟩
  change bs.val[b.val]? = _
  rw [set,List.getElem?_set_ne fun same => eq (UScalar.eq_of_val_eq same.symm)]
  exact place

private theorem Calm.flags {ps} (calm : Calm g h i) (marks : SourceImage.Flags h ps v) :
    Calm g v i := by
  induction marks with
  | none => exact calm
  | next edit _ ih => exact ih (calm.marked edit (.inl rfl))

private theorem ordinary {a : graph.Algorithm} (kind : a.kind ≠ .Family) :
    contents g a = rowJobs g a.opens ++
      (a.properties.val.map (propJob g) ++ rowJobs g a.output) := by
  unfold Discovery.contents
  split <;> first | contradiction | rfl

/-- A splice redirects a call, or the member that holds it. A clause without the call has
neither of them. -/
private theorem Calm.splice {holder} (edit : Replacement g h node holder id)
    (holds : ∀ m, holder = some m → Holds g node m) (free : ¬Needed g i (.row node)) :
    Calm g h i := by
  cases holder with
  | none =>
    obtain ⟨e,ns,read,rfl,set⟩ := edit
    refine ⟨fun n f live at_ => ?_,fun b a _ at_ => ⟨a,at_,rfl,rfl⟩,
      fun t _ order => (children_same rfl rfl t).trans order⟩
    change ns.val[n.val]? = _
    rw [set,List.getElem?_set_ne]
    · exact at_
    intro eq
    cases UScalar.eq_of_val_eq eq
    exact free live
  | some m =>
    obtain ⟨p,ms,read,rfl,set⟩ := edit
    obtain ⟨_,a,_,_,out,member,stored,kind,_,_,_,_,_,_,last,single⟩ := holds m rfl
    cases Option.some.inj (member.symm.trans read)
    refine ⟨fun _ _ _ at_ => at_,fun b c live at_ => ⟨c,at_,rfl,?_⟩,
      fun t _ order => (children_same rfl rfl t).trans order⟩
    by_cases family : c.kind = .Family
    · unfold Discovery.contents
      rw [family]
      rfl
    have fields : c.properties.val.map (propJob {g with members := ms}) =
        c.properties.val.map (propJob g) := by
      refine List.map_congr_left fun f hit => ?_
      by_cases eq : f = m
      · subst eq
        refine (free ?_).elim
        have one : Needed g i (.body p.body) := by
          refine .next (.body at_) live ?_
          change _ ∈ contents g c
          rw [ordinary family]
          exact List.mem_append_right _ (List.mem_append_left _
            (List.mem_map.mpr ⟨f,hit,by simp [propJob,member]⟩))
        refine .next (.body stored) one ?_
        change _ ∈ contents g a
        rw [ordinary (by rw [kind]; nofun)]
        exact List.mem_append_right _ (List.mem_append_right _ (by simp [rowJobs,last,single]))
      unfold propJob
      change (match ms.val[f.val]? with | none => _ | some p => _) = _
      rw [set,List.getElem?_set_ne fun same => eq (UScalar.eq_of_val_eq same.symm)]
      rfl
    rw [ordinary family,ordinary family,fields]
    rfl

private theorem Calm.slot {kind} (safe : Absent.Readable g)
    (call : graph.Graph.slot g kind = .ok (id,h)) : Calm g h i := by
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at call
  obtain ⟨w,push,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  refine Calm.grow ⟨fun _ _ h => h,fun _ _ h => h,fun j a read => ?_,fun _ _ h => h,
    fun _ _ h => h,fun _ _ h => h,.refl _,rfl⟩ safe
  change w.val[j]? = some a
  rw [Host.pushedAny push,List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).choose]
  exact read

/-- A clause that waits, or that one of the visits will mark. -/
private def Wild (g : graph.Graph) (todo : List modules.acquire.Step) (i : graph.Instance) :
    Prop :=
  (∃ a, g.bodies.val[i.val]? = some a ∧ a.pending = true) ∨
    ∃ c x w, modules.acquire.Step.Visit c x ∈ todo ∧ x.branch = some w ∧ w.body = i

/-- A call that the loader can still replace. -/
private def Live (todo : List modules.acquire.Step) (n : graph.Node) : Prop :=
  (∃ c x, modules.acquire.Step.Visit c x ∈ todo ∧ x.branch = none ∧ x.node = n) ∨
    ∃ r u e, modules.acquire.Step.Complete r u e ∈ todo ∧ r.literal.node = n

private theorem Wild.tail (hit : Wild g todo i) : Wild g (x :: todo) i :=
  hit.imp id fun ⟨c,y,w,mem,rest⟩ => ⟨c,y,w,List.mem_cons_of_mem _ mem,rest⟩

private theorem Live.tail (hit : Live todo n) : Live (x :: todo) n :=
  hit.imp (fun ⟨c,y,mem,rest⟩ => ⟨c,y,List.mem_cons_of_mem _ mem,rest⟩)
    fun ⟨q,u,e,mem,rest⟩ => ⟨q,u,e,List.mem_cons_of_mem _ mem,rest⟩

/-- Each of these clauses is a tree without modules, and it contains no such call. -/
private structure Wood (g : graph.Graph) (todo : List modules.acquire.Step) : Prop where
  groves : ∀ i, Wild g todo i → Grove g i
  apart : ∀ i, Wild g todo i → ∀ n, Live todo n → ¬Needed g i (.row n)
  inside : ∀ n, Live todo n → n.val < g.nodes.val.length

private theorem Wood.move (wood : Wood g todo) (safe : Absent.Readable g)
    (calm : ∀ i, Wild g todo i → Calm g h i) (wild : ∀ i, Wild h tasks i → Wild g todo i)
    (live : ∀ n, Live tasks n → Live todo n)
    (size : g.nodes.val.length ≤ h.nodes.val.length) : Wood h tasks := by
  have each := fun i hit => (wood.groves i hit).move safe (calm i hit)
  exact ⟨fun i hit => (each i (wild i hit)).1,
    fun i hit n at_ below => wood.apart i (wild i hit) n (live n at_)
      ((each i (wild i hit)).2 _ below),
    fun n at_ => (wood.inside n (live n at_)).trans_le size⟩

private theorem flagged {ps} (marks : SourceImage.Flags g ps h) {j : graph.Instance}
    (each : ∀ p ∈ ps, p.body = j) : h.nodes = g.nodes ∧ ∀ (i : graph.Instance) a,
      h.bodies.val[i.val]? = some a → a.pending = true →
        i = j ∨ ∃ b, g.bodies.val[i.val]? = some b ∧ b.pending = true := by
  induction marks with
  | none => exact ⟨rfl,fun _ a read wait => .inr ⟨a,read,wait⟩⟩
  | @next g h v p ps edit _ ih =>
    obtain ⟨same,rest⟩ := ih fun q mem => each q (List.mem_cons_of_mem _ mem)
    obtain ⟨a,bs,read,rfl,set⟩ := edit
    refine ⟨same,fun i b at_ wait => ?_⟩
    rcases rest i b at_ wait with eq | ⟨c,old,waiting⟩
    · exact .inl eq
    by_cases eq : i = p.body
    · exact .inl (eq.trans (each p List.mem_cons_self))
    change bs.val[i.val]? = some c at old
    rw [set,List.getElem?_set_ne fun same => eq (UScalar.eq_of_val_eq same.symm)] at old
    exact .inr ⟨c,old,waiting⟩

private theorem Wood.deferred {c y w ps} (wood : Wood g (.Visit c y :: todo))
    (safe : Absent.Readable g) (tag : y.branch = some w) (marks : SourceImage.Flags g ps h)
    (each : ∀ p ∈ ps, p.body = w.body) : Wood h todo := by
  obtain ⟨same,flags⟩ := flagged marks each
  refine wood.move safe (fun _ _ => Calm.refl.flags marks) ?_ (fun _ => Live.tail)
    (by rw [same])
  rintro i (⟨a,read,wait⟩ | visit)
  · rcases flags i a read wait with rfl | old
    · exact .inr ⟨c,y,w,List.mem_cons_self,tag,rfl⟩
    exact .inl old
  exact Wild.tail (.inr visit)

private theorem Wood.splice {holder} (wood : Wood g (x :: todo)) (safe : Absent.Readable g)
    (edit : Replacement g h node holder id) (holds : ∀ m, holder = some m → Holds g node m)
    (live : Live (x :: todo) node) : Wood h todo := by
  have same : h.bodies = g.bodies ∧ h.nodes.val.length = g.nodes.val.length := by
    cases holder <;> obtain ⟨_,_,_,rfl,set⟩ := edit
    · exact ⟨rfl,by simp [set]⟩
    exact ⟨rfl,rfl⟩
  refine wood.move safe (fun i hit => Calm.splice edit holds (wood.apart i hit _ live))
    ?_ (fun _ => Live.tail) same.2.ge
  intro i hit
  unfold Wild at hit
  rw [same.1] at hit
  exact Wild.tail hit

/-- Each clause of a region is a tree without modules. -/
private theorem region_grove {base : graph.Graph} (part : Region base h root)
    (inside : root.val < h.bodies.val.length)
    (small : h.bodies.val.length - base.bodies.val.length +
      (h.nodes.val.length - base.nodes.val.length) ≤ 800000000)
    (own : ∀ (b : graph.Instance) a, b ≠ root → Needed h root (.body b) →
      h.bodies.val[b.val]? = some a → a.module = none)
    (clause : ClauseOf h root i) : Grove h i := by
  obtain ⟨_,_,tree,few⟩ :=
    (local_count part.edges inside part.single part.fresh).compact part.readable
  obtain ⟨_,_,mine,less⟩ := tree_within part.readable tree clause.needed
  refine Grove.start mine (by omega) fun b a live read =>
    own b a ?_ (needed_within clause.needed live) read
  rintro rfl
  exact clause.apart part.single live

/-- A text that parses without errors has at most 2,097,152 units. -/
private theorem short_text {t : Slice U16} {cap : Usize} {profile : reader.Profile}
    {d : raw.Document} (read : parser.parse t cap profile = .ok d)
    (clean : d.diagnostics.errors.val = 0) : t.val.length ≤ 2097152 := by
  by_contra long
  obtain ⟨_,again,_,_,_,_,_,_,error⟩ := RustM3.source_limit t cap profile (by omega)
  cases Result.ok_injective (read.symm.trans again)
  omega

/-- A request adds the clauses of one new document. They share no record with what stood
there before. -/
private theorem issued {q : Request} {item : SourceImage.Resource}
    (wood : Wood g (.Visit q.context q.literal :: todo))
    (eager : ∀ s, Recorded k.state (Imported.next l) s → q.literal.branch = none)
    (access : GraphAccess g) (form : Registered g) (cap : Capacity g (spare 380 l))
    (ranges : ∀ s, Recorded k.state (Imported.next l) s → NewRegions l g q item)
    (step : Issued l g q item k h out todo tasks) : Wood h tasks := by
  cases step with
  | unchanged same =>
    rw [same]
    exact wood.move access.safe (fun _ _ => Calm.words _) (fun _ => Wild.tail)
      (fun _ => Live.tail) le_rfl
  | @child room text v s sources arena root a left held xs depth count nested log response
      saved clean low put tagged scan record =>
    rw [← sent_cost count log 380] at cap
    obtain ⟨ready,amount⟩ := saved.budget clean Discovery.allocation_rate cap
    have growth := Discovery.region (l := sent l v) saved clean put Discovery.allocation_rate cap
    change Discovery.added g (tag arena (Imported.next l) root a) ≤ _ at growth
    have part : Region g (tag arena (Imported.next l) root a) root := ((ranges _ record).children depth count room nested text response v log)
      s sources saved clean low arena root a left put
    have read := saved.parsed
    have charge := region_rate _ _ _ _ read clean
    have short := short_text read clean
    have same : s.text = text := congrArg modules.source.Source.text saved.entry
    rw [← same] at read
    have fit := Imported.budget (u := Imported.next l) read
      (ready.space.restrict (Nat.le_add_right _ _)) (by omega)
    have mark := put.tagged
    rw [← tagged] at growth part mark
    unfold Discovery.added at growth
    obtain ⟨b,bs,at_,eq,set⟩ := mark
    have bodies : h.bodies.val =
        arena.bodies.val.set root.val {b with module := some (Imported.next l)} := by
      rw [eq]
      exact set
    have size : h.bodies.val.length = arena.bodies.val.length := by rw [bodies,List.length_set]
    have inside : root.val < h.bodies.val.length := by
      rw [size]
      exact (List.getElem?_eq_some_iff.mp at_).choose
    have other : ∀ b : graph.Instance, b ≠ root →
        h.bodies.val[b.val]? = arena.bodies.val[b.val]? := fun b ne => by
      rw [bodies,List.getElem?_set_ne fun eq => ne (UScalar.eq_of_val_eq eq.symm)]
    have edges := region_sites part scan
    -- the clauses of the new document
    have fresh : ∀ i, ClauseOf h root i → Grove h i := fun i clause => by
      refine region_grove part inside (growth.trans (charge.trans (by omega))) ?_ clause
      intro b a ne live place
      rw [other b ne] at place
      exact lowered_alone read form.sound.blank form.sound.members ready.indexed fit
        put.appended.1 b.val a (part.fresh _ live) place
    -- the clauses from before
    have calm : ∀ i, Wild g (.Visit q.context q.literal :: todo) i → Calm g h i := by
      intro i hit
      refine (Calm.grow put.appended.2.2.1 access.safe).marked (unit := some (Imported.next l)) ⟨b,bs,at_,eq,set⟩
        (.inr fun live => ?_)
      have low := ((wood.groves i hit).stored access.safe).1 root live
      have high : g.bodies.val.length ≤ root.val := part.fresh _ .start
      omega
    have back := fun i hit => (wood.groves i hit).move access.safe (calm i hit)
    have wild : ∀ i, Wild h (Loading.visits (Imported.child (Imported.next l) q held) xs.val ++
        .Complete q (Imported.next l) out.errors :: todo) i →
          Wild g (.Visit q.context q.literal :: todo) i ∨ ClauseOf h root i := by
      rintro i (⟨c,place,wait⟩ | ⟨c,y,w,mem,tag,rfl⟩)
      · left
        left
        have old : ∃ z, arena.bodies.val[i.val]? = some z ∧ z.pending = true := by
          by_cases ne : i = root
          · subst ne
            rw [bodies,List.getElem?_set_self (List.getElem?_eq_some_iff.mp at_).choose] at place
            cases Option.some.inj place
            exact ⟨b,at_,wait⟩
          exact ⟨c,(other i ne).symm.trans place,wait⟩
        obtain ⟨z,place,wait⟩ := old
        obtain ⟨_,flags⟩ := source_append_pending put.appended.1
        have hit := congrArg (·[i.val]?) flags
        simp only [List.getElem?_map,place,Option.map_some,wait] at hit
        by_cases prior : i.val < g.bodies.val.length
        · rw [List.getElem?_append_left (by simpa using prior),List.getElem?_map] at hit
          obtain ⟨y,before,eq⟩ := Option.map_eq_some_iff.mp hit.symm
          exact ⟨y,before,eq⟩
        rw [List.getElem?_append_right (by simpa using prior)] at hit
        have no := List.eq_of_mem_replicate (List.mem_of_getElem? hit.symm)
        cases no
      rcases List.mem_append.mp mem with new | old
      · obtain ⟨z,at_,eq⟩ := List.mem_map.mp new
        cases eq
        have under := (edges _ at_).2
        rw [tag] at under
        exact .inr under
      rcases List.mem_cons.mp old with eq | old
      · cases eq
      exact .inl (Wild.tail (.inr ⟨c,y,w,old,tag,rfl⟩))
    have live : ∀ n, Live (Loading.visits (Imported.child (Imported.next l) q held) xs.val ++
        .Complete q (Imported.next l) out.errors :: todo) n →
          Live (.Visit q.context q.literal :: todo) n ∨
            ∃ y ∈ xs.val, y.branch = none ∧ y.node = n := by
      rintro n (⟨c,y,mem,tag,rfl⟩ | ⟨p,u,e,mem,rfl⟩)
      · rcases List.mem_append.mp mem with new | old
        · obtain ⟨z,at_,eq⟩ := List.mem_map.mp new
          cases eq
          exact .inr ⟨_,at_,tag,rfl⟩
        rcases List.mem_cons.mp old with eq | old
        · cases eq
        exact .inl (Live.tail (.inl ⟨c,y,old,tag,rfl⟩))
      rcases List.mem_append.mp mem with new | old
      · obtain ⟨_,_,eq⟩ := List.mem_map.mp new
        cases eq
      rcases List.mem_cons.mp old with eq | old
      · cases eq
        exact .inl (.inl ⟨_,_,List.mem_cons_self,eager _ record,rfl⟩)
      exact .inl (Live.tail (.inr ⟨p,u,e,old,rfl⟩))
    refine ⟨fun i hit => ?_,fun i hit n at_ below => ?_,fun n at_ => ?_⟩
    · rcases wild i hit with old | clause
      · exact (back i old).1
      exact fresh i clause
    · rcases wild i hit with old | clause
      · have prior := (back i old).2 _ below
        rcases live n at_ with known | ⟨y,mem,_,rfl⟩
        · exact wood.apart i old n known prior
        have low := ((wood.groves i old).stored access.safe).2 _ prior
        have high : g.nodes.val.length ≤ y.node.val := part.fresh _ (edges y mem).1
        omega
      rcases live n at_ with known | ⟨y,mem,tag,rfl⟩
      · have low := wood.inside n known
        have high : g.nodes.val.length ≤ n.val :=
          part.fresh _ (needed_within clause.needed below)
        omega
      have under := (edges y mem).2
      rw [tag] at under
      exact under i clause below
    rcases live n at_ with known | ⟨y,mem,_,rfl⟩
    · have low := (List.getElem?_eq_getElem (wood.inside n known))
      have keep := put.appended.2.2.1.1 _ _ low
      have same : h.nodes = arena.nodes := by rw [eq]
      rw [same]
      exact (List.getElem?_eq_some_iff.mp keep).choose
    exact (source_site_reachable part.edges part.readable scan y mem).2

private theorem after (wood : Wood g (x :: todo)) (access : GraphAccess g) (form : Registered g)
    (before : Walking 380 o l g units (x :: todo)) (head : AtHead o l g x)
    (call : Loader.step l g r o.table x = .ok (k,h,out))
    (step : Effect o l g r units todo x k h out ids tasks) : Wood h tasks := by
  have files := before.loaded.state.files
  have still : Wood g todo := wood.move access.safe (fun _ _ => Calm.refl) (fun _ => Wild.tail)
    (fun _ => Live.tail) le_rfl
  cases step with
  | refused => exact still
  | deferred tag run =>
    obtain ⟨_,_,marks,each⟩ := flag_write (Loading.postponed tag run)
    exact wood.deferred access.safe tag marks each
  | @fresh c y t word record _ _ _ _ _ sel empty fetch =>
    have room := (before.loaded.booked.limits files).2
    have eager : ∀ s, Recorded k.state (Imported.next l) s → y.branch = none :=
      fun s hit => entered_eager call room hit
    exact issued (q := requestAt l c y t) wood eager access form
      before.loaded.state.reserve.graph
      (fun s hit => (head (eager s hit) t word record sel).2.2 empty) (issued_stack room fetch)
  | @cached c y t word item u s id _ _ _ chosen _ entry root hit =>
    cases hit with
    | over => exact still
    | paid _ _ _ edit _ =>
      cases tag : y.branch with
      | some w =>
        obtain ⟨_,_,marks,each⟩ := flag_write (Loading.postponed tag call)
        exact wood.deferred access.safe tag marks each
      | none =>
        obtain ⟨reads,_⟩ := head tag t word item chosen
        exact wood.splice access.safe edit reads.holder
          (.inl ⟨c,y,List.mem_cons_self,tag,rfl⟩)
  | closed frame _ edit _ =>
    exact wood.splice access.safe edit (fun m eq => (frame.site.holder m).mp eq)
      (.inr ⟨_,_,_,List.mem_cons_self,rfl⟩)

/-- The document of the caller is one region below the native definitions. -/
private theorem begun (one : OneDocument) (first : Departure 380 o l g r tasks) : Wood g tasks := by
  have access := GraphAccess.initial first
  cases first with
  | @start t cap e h root a n prior names xs fit legal read clean stage region hit found init make
      built scan linked w stack =>
    have separate := one.root _ _ _ _ read clean
    obtain ⟨part,inside⟩ :=
      root_regions _ _ _ _ _ fit _ read separate _ _ _ _ stage _ hit _ built.names
    obtain ⟨index,funds⟩ := root_budget read stage.first
    have start := ParserRoom.offsets stage.first
    have blank := List.length_eq_zero_iff.mp start.bodies
    have edges := region_sites part scan
    let policy : budget.Policy := ⟨budget.MAX_BYTES,none⟩
    obtain ⟨links,within⟩ := source_links stage read (Unloaded.without_resources fit) policy
    obtain ⟨_,tab,change⟩ := Absent.before_members stage read
    have members := PropertyOwners.append _ _ _ _ (PropertyOwners.empty e stage.first) _
      stage.appended
    have source := (change.holds (tab.safe start (ParserRoom.Extent.indices read))).readable members
    have alone := lowered_alone read
      (by rw [start.patterns]; exact Nat.zero_lt_one)
      (by rw [List.length_eq_zero_iff.mp start.members]; exact nofun) index funds stage.appended
    obtain ⟨_,_,tree,few⟩ := sufficient links (within _ hit) (separate _ hit _ _ stage.first stage.appended)
      |>.compact source
    have calm : Calm h {o.graph with names} root := by
      have keep : Calm h o.graph root := Calm.grow stage.ready.holds source
      exact ⟨keep.nodes,keep.bodies,fun t es order =>
        (children_same (g := o.graph) rfl rfl t).trans (keep.kids t es order)⟩
    have size := Absent.lowered_size stage read
    have price := region_rate _ _ _ _ read clean
    have short := short_text read clean
    have whole : Grove h root := Grove.start tree (by omega)
      fun b a _ place => alone b.val a (by rw [blank]; exact Nat.zero_le _) place
    have fresh : ∀ i, ClauseOf {o.graph with names} root i → Grove {o.graph with names} i :=
      fun i clause => (whole.move source calm).1.within access.safe clause.needed
    have wild : ∀ i, Wild {o.graph with names} (Loading.visits top xs.val) i →
        ClauseOf {o.graph with names} root i := by
      rintro i (⟨c,place,wait⟩ | ⟨c,y,w,mem,tag,rfl⟩)
      · have waits : ∃ z, h.bodies.val[i.val]? = some z ∧ z.pending = true := by
          by_cases low : i.val < h.bodies.val.length
          · have get := List.getElem?_eq_getElem low
            cases Option.some.inj ((stage.ready.holds.2.2.1 _ _ get).symm.trans place)
            exact ⟨_,get,wait⟩
          obtain ⟨_,_,no⟩ :=
            source_prelude_branches stage.install i.val c (Nat.le_of_not_lt low) place
          rw [no] at wait
          cases wait
        obtain ⟨z,place,wait⟩ := waits
        obtain ⟨_,flags⟩ := source_append_pending stage.appended
        have hit := congrArg (·[i.val]?) flags
        simp only [List.getElem?_map,place,Option.map_some,wait,blank,List.map_nil,
          List.nil_append] at hit
        have no := List.eq_of_mem_replicate (List.mem_of_getElem? hit.symm)
        cases no
      obtain ⟨z,at_,eq⟩ := List.mem_map.mp mem
      cases eq
      have under := (edges _ at_).2
      rw [tag] at under
      exact under
    have live : ∀ n, Live (Loading.visits top xs.val) n → ∃ y ∈ xs.val, y.branch = none ∧
        y.node = n := by
      rintro n (⟨c,y,mem,tag,rfl⟩ | ⟨p,u,e,mem,rfl⟩) <;> obtain ⟨z,at_,eq⟩ := List.mem_map.mp mem <;>
        cases eq
      exact ⟨_,at_,tag,rfl⟩
    refine ⟨fun i hit => fresh i (wild i hit),fun i hit n at_ below => ?_,fun n at_ => ?_⟩
    · obtain ⟨y,mem,tag,rfl⟩ := live n at_
      have under := (edges y mem).2
      rw [tag] at under
      exact under i (wild i hit) below
    obtain ⟨y,mem,_,rfl⟩ := live n at_
    exact (source_site_reachable access.edges access.safe scan y mem).2

private theorem travelled (one : OneDocument) (path : Journey 380 o l g r units tasks) :
    Wood g tasks := by
  induction path with
  | beginAt first => exact begun one first
  | @advance l _ _ _ _ _ w _ _ _ _ _ prev before _ _ _ head call step _ _ ih =>
    exact after (l := {l with work := w}) ih prev.access prev.registered (before.work _) head
      call step

/-- The text of each waiting clause is a tree without modules. -/
theorem waiting_trees : Waiting := by
  intro t cap profile ops policy table d l fit legal read clean call i a place wait
  obtain ⟨single,_,live⟩ := Expansion.ParserJobs.source_documents
  obtain ⟨_,_,again,first,budget,_⟩ := ParserRoom.Meter.parser_storage t cap profile
  cases Result.ok_injective (again.symm.trans read)
  obtain ⟨_,_,_,stage,_⟩ := initial_more (left := Resources.count table.resources.val)
    (ops := ops) first budget (Resources.sufficient (allocation_room read) fit)
  obtain ⟨_,_,b,slot,atEnd⟩ := single.single.recovery live fit legal read clean stage call
  dsimp only at atEnd
  obtain ⟨_,_,_,_,_,path,_⟩ := atEnd
  have wood := travelled single.single path
  have old : ∃ z, b.bodies.val[i.val]? = some z ∧ z.pending = true := by
    have given := slot
    simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at given
    obtain ⟨v,push,given⟩ := returned given
    obtain ⟨_,eq⟩ := Prod.mk.inj (Result.ok_injective given)
    rw [← eq] at place
    change v.val[i.val]? = some a at place
    rw [Host.pushedAny push] at place
    by_cases low : i.val < b.bodies.val.length
    · rw [List.getElem?_append_left low] at place
      exact ⟨a,place,wait⟩
    rw [List.getElem?_append_right (Nat.le_of_not_lt low)] at place
    cases List.mem_singleton.mp (List.mem_of_getElem? place)
    cases wait
  obtain ⟨⟨⟨k,u,tree,few⟩,_⟩,_⟩ :=
    (wood.groves i (.inl old)).move path.access.safe (Calm.slot path.access.safe slot)
  exact ⟨k,u,tree,few⟩

end RustM4.Configured.SourceEntering
