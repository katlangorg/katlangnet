import Proofs.M4.GraceReason
import Proofs.M4.Index

/-! First certain use in a closed body. The order here is the occurrence
list supplied by detection, including the callee-first positions of D1.
The cache may advance on an uncertain read. The set of reported names
does not. Replay the ordered report calls on the original sink so a
diagnostic limit consumes exactly those slots. -/

namespace RustM4.FirstUse

open Aeneas.Std katlang_kernel «structure» gain RustM2
open reports.detection

structure Use (g : graph.Graph) (s : scope.Scopes) (f : Facts) (n : graph.Node)
    (key : graph.Name) (edge : Option graph.Node) where
  expr : graph.Expression
  stored : g.nodes.val[n.val]? = some expr
  spelling : expr.term = .Read key
  occ : scope.Occurrence
  position : s.sites.val[n.val]? = some (some occ)
  outside : occ.in_open = false
  binding : Reference
  bound : f.references.val[n.val]? = some binding
  absent : binding.resolution = .Missing
  dot : «structure».fallback g s n = .ok edge

inductive Ignored (g : graph.Graph) (s : scope.Scopes) (f : Facts) (n : graph.Node) : Prop
  | other {e} : g.nodes.val[n.val]? = some e → (∀ k, e.term ≠ .Read k) → Ignored g s f n
  | detached {e k} : g.nodes.val[n.val]? = some e → e.term = .Read k →
      scope.Scopes.site s n = .ok none → Ignored g s f n
  | opening {e k o} : g.nodes.val[n.val]? = some e → e.term = .Read k →
      scope.Scopes.site s n = .ok (some o) → o.in_open = true → Ignored g s f n
  | known {e k o r} : g.nodes.val[n.val]? = some e → e.term = .Read k →
      scope.Scopes.site s n = .ok (some o) → o.in_open = false →
      f.references.val[n.val]? = some r → r.resolution ≠ .Missing → Ignored g s f n

/-- Evidence about the receiver and owner lookup, independently of the
report accumulator. None of the three negative cases reserves the name. -/
inductive Gate (g : graph.Graph) (s : scope.Scopes) (f : Facts) (map : overlay.Map)
    (id : graph.Instance) (key : graph.Name) (edge : Option graph.Node) (c : Gains) :
    Bool → Gains → Prop
  | inactive : participates map f edge = .ok false → Gate g s f map id key edge c false c
  | provisional {d} : participates map f edge = .ok true →
      c.certain_miss g s f id edge = .ok (false,d) → Gate g s f map id key edge c false d
  | lookup {d z b} : participates map f edge = .ok true →
      c.certain_miss g s f id edge = .ok (true,d) →
      d.settled g s f id key none = .ok (b,z) → Gate g s f map id key edge c b z

structure Notice where
  site : Option graph.Site
  key : graph.Name
  edge : Option graph.Node

/-- The state used for deduplication is just a list of binding names.
An accepted occurrence records its own extent and written fallback. -/
inductive Order (g : graph.Graph) (s : scope.Scopes) (f : Facts) (map : overlay.Map)
    (id : graph.Instance) :
    List graph.Node → Gains → List graph.Name → List Notice → Gains → Prop
  | done {c seen} : Order g s f map id [] c seen [] c
  | skip {n ns c seen xs z} : Ignored g s f n →
      Order g s f map id ns c seen xs z → Order g s f map id (n::ns) c seen xs z
  | repeated {n ns c seen xs z key edge} : Use g s f n key edge → key ∈ seen →
      Order g s f map id ns c seen xs z → Order g s f map id (n::ns) c seen xs z
  | wait {n ns c seen xs z key edge d} : Use g s f n key edge → key ∉ seen →
      Gate g s f map id key edge c false d →
      Order g s f map id ns d seen xs z → Order g s f map id (n::ns) c seen xs z
  | first {n ns c seen xs z key edge d} (u : Use g s f n key edge) : key ∉ seen →
      Gate g s f map id key edge c true d →
      Order g s f map id ns d (key::seen) xs z →
      Order g s f map id (n::ns) c seen (⟨u.expr.site,key,edge⟩::xs) z

def replay (id : graph.Instance) (z : Gains) : List Notice → reports.Reports →
    Result (reports.Reports × Gains)
  | [],r => .ok (r,z)
  | h::xs,r => do
    let r' ← reports.Reports.error r .Detection h.site (.Detection (.Undeclared id h.key h.edge))
    replay id z xs r'

variable {g : graph.Graph} {s : scope.Scopes} {f : Facts} {map : overlay.Map}
  {id : graph.Instance} {n : graph.Node} {c z : Gains} {key : graph.Name}
  {edge : Option graph.Node} {i j : Iter graph.Node} {prior : reports.Reports}
  {t : scope.Index Unit} {ns : List graph.Node} {seen : List graph.Name} {xs : List Notice}

/-- A bare read still needs the owner question. It has no receiver
question and starts with exactly the same dependency cache. -/
theorem bare {b : Bool} (settled : c.settled g s f id key none = .ok (b,z)) :
    Gate g s f map id key none c b z :=
  .lookup (by simp [participates]) (by simp [Gains.certain_miss]) settled

theorem pending {level : scope.Level} {e : graph.Expression} {r : Reference}
    {receiver field loc args fallback}
    (stored : s.levels.val[id.val]? = some level) (waiting : level.region ≠ 0#usize)
    (expr : g.nodes.val[n.val]? = some e) (spelling : e.term = .Dot receiver field loc args fallback)
    (refAt : f.references.val[n.val]? = some r) (changing : r.route = .Extension .May) :
    c.certain_miss g s f id (some n) = .ok (false,c) := by
  simp [Gains.certain_miss,scope.Scopes.level,fetch,stored,waiting,Roles.reference refAt,
    (Admit.expr_iff ..).mpr expr,spelling,changing]

open scoped Classical in
theorem certain {m : graph.Member} {p : graph.Property} {level : scope.Level} {clear : Bool}
    (h : FixedMiss.Receiver g s f m p) (u : FixedMiss.Use g f m p n)
    (stored : s.levels.val[id.val]? = some level) (waiting : level.region ≠ 0#usize)
    (chain : FixedMiss.Opens s (some p.body) clear)
    (stable : FixedMiss.Stable p.body h.facts h.level clear) :
    c.certain_miss g s f id (some n) = .ok (true,c) := by
  have hold := h.retains u.head u.reads u.selected u.direct stored waiting chain (.Extension .Always)
  have miss : c.marker_miss g s f id u.receiver (.Extension .Always) = .ok (true,c) := by
    simp [Gains.marker_miss,hold,stable]
  have read := (Admit.expr_iff ..).mpr u.head
  have head : queries.path_head g u.receiver = .ok u.receiver := by
    have one : plain g u.receiver = .ok u.receiver := by
      rw [plain,plain_loop]
      simp [read,u.reads]
    rw [queries.path_head,queries.head]
    simp only [↓reduceIte,one,bind_ok]
    rw [queries.head_loop]
    simp [read,u.reads]
  cases available : Access.unaffected s level <;>
    simp [Gains.certain_miss,scope.Scopes.level,fetch,stored,Roles.reference u.edgeAt,
      (Admit.expr_iff ..).mpr u.dot,u.step,u.certain.1,head,read,u.reads,Access.unused stored,
      available,miss]

theorem unique (order : Order g s f map id ns c seen xs z) :
    (xs.map (·.key)).Nodup ∧ ∀ k ∈ xs.map (·.key), k ∉ seen := by
  induction order with
  | done => simp
  | skip _ _ ih | repeated _ _ _ ih | wait _ _ _ _ ih => exact ih
  | @first _ _ _ _ _ _ key _ _ _ fresh _ _ ih =>
    refine ⟨List.nodup_cons.mpr ⟨fun h => ih.2 key h List.mem_cons_self,ih.1⟩,?_⟩
    intro k h
    rcases List.mem_cons.mp h with eq|old
    · exact eq ▸ fresh
    exact fun mem => ih.2 k old (List.mem_cons_of_mem _ mem)

private theorem skip (next : core.slice.iter.IteratorSliceIter.next i = .ok (some n,j))
    (h : Ignored g s f n) :
    closed_loop i g s f map id prior c t = closed_loop j g s f map id prior c t := by
  rw [closed_loop]
  cases h with
  | @other e stored off =>
    cases form : e.term <;> first
      | exact False.elim (off _ form)
      | simp [next,(Admit.expr_iff ..).mpr stored,form]
  | detached stored read site => simp [next,(Admit.expr_iff ..).mpr stored,read,site]
  | opening stored read site opened => simp [next,(Admit.expr_iff ..).mpr stored,read,site,opened]
  | @known e k occ r stored read site outside get bound =>
    cases found : r.resolution <;>
      first
      | exact False.elim (bound found)
      | simp [next,(Admit.expr_iff ..).mpr stored,read,site,Roles.reference get,found]

private theorem lookup (ok : Ownership.Aligned t)
    (knows : ∀ k, Ownership.Entry t k 0#usize () ↔ k ∈ seen) (k : graph.Name) :
    scope.Index.get t k 0#usize = .ok (if k ∈ seen then some () else none) := by
  obtain ⟨answer,get,test⟩ := Ownership.indexed ok k 0#usize
  rw [get]
  have iff := (test ()).trans (knows k)
  split
  next h => rw [iff.mpr h]
  next h => cases answer <;> simp_all

private theorem insert (ok : Ownership.Aligned t)
    (knows : ∀ k, Ownership.Entry t k 0#usize () ↔ k ∈ seen)
    (fresh : key ∉ seen) (room : t.entries.val.length + (n::ns).length ≤ Usize.max) :
    ∃ t', scope.Index.insert t key 0#usize () = .ok (true,t') ∧ Ownership.Aligned t' ∧
      (∀ k, Ownership.Entry t' k 0#usize () ↔ k ∈ key::seen) ∧
      t'.entries.val.length + ns.length ≤ Usize.max := by
  simp only [List.length_cons] at room
  obtain ⟨flag,t',step,aligned,iff,grow⟩ := Ownership.insert ok key 0#usize () (by omega)
  have added : flag = true := iff.mpr (by rintro ⟨⟨⟩,h⟩; exact fresh ((knows key).mp h))
  rw [ite_eq_left added] at grow
  have keep (k) : Ownership.Entry t' k 0#usize () ↔ k ∈ key::seen := by
    rw [grow.2]
    simp [knows,or_comm]
  have bound : t'.entries.val.length + ns.length ≤ Usize.max := by
    rw [grow.1,List.length_append,List.length_singleton]
    omega
  rw [added] at step
  exact ⟨t',step,aligned,keep,bound⟩

set_option maxHeartbeats 2400000 in
theorem loop (order : Order g s f map id ns c seen xs z)
    (rest : Rest i ns) (ok : Ownership.Aligned t)
    (knows : ∀ k, Ownership.Entry t k 0#usize () ↔ k ∈ seen)
    (room : t.entries.val.length + ns.length ≤ Usize.max) (r : reports.Reports) :
    closed_loop i g s f map id r c t = replay id z xs r := by
  induction order generalizing i t r with
  | done =>
    rw [closed_loop,exhausted rest,bind_ok]
    rfl
  | skip h _ ih =>
    obtain ⟨j,next,tail⟩ := more rest
    rw [skip next h]
    exact ih tail ok knows (by simp only [List.length_cons] at room; omega) r
  | @repeated n ns c seen xs z key edge u mem _ ih =>
    obtain ⟨j,next,tail⟩ := more rest
    have read := lookup ok knows key
    rw [ite_eq_left mem] at read
    rw [closed_loop]
    simpa [next,(Admit.expr_iff ..).mpr u.stored,u.spelling,scope.Scopes.site,fetch,u.position,
      u.outside,Roles.reference u.bound,u.absent,u.dot,read,core.option.Option.is_none] using
      ih tail ok knows (by simp only [List.length_cons] at room; omega) r
  | @wait n ns c seen xs z key edge d u fresh gate _ ih =>
    obtain ⟨j,next,tail⟩ := more rest
    have read := lookup ok knows key
    rw [ite_eq_right fresh] at read
    have finish := ih tail ok knows (by simp only [List.length_cons] at room; omega) r
    rw [closed_loop]
    cases gate <;>
      simp [(Admit.expr_iff ..).mpr u.stored,u.spelling,scope.Scopes.site,fetch,u.position,
        u.outside,Roles.reference u.bound,u.absent,u.dot,core.option.Option.is_none, *]
  | @first n ns c seen xs z key edge d u fresh gate _ ih =>
    obtain ⟨j,next,tail⟩ := more rest
    have read := lookup ok knows key
    rw [ite_eq_right fresh] at read
    obtain ⟨_,step,aligned,keep,bound⟩ := insert ok knows fresh room
    have finish := ih tail aligned keep bound
    rw [closed_loop]
    cases gate with
    | lookup participates fixed stable =>
      simp [next,(Admit.expr_iff ..).mpr u.stored,u.spelling,scope.Scopes.site,fetch,u.position,
        u.outside,Roles.reference u.bound,u.absent,u.dot,read,core.option.Option.is_none,participates,
        fixed,stable,step,reports.detection.Reports.detect,finish,replay]

theorem closed_order {summary : Summary} (stored : f.summaries.val[id.val]? = some summary)
    (order : Order g s f map id summary.detected.val c [] xs z) (r : reports.Reports) :
    closed g s f map id r c = replay id z xs r := by
  obtain ⟨t,start,ok,empty,none⟩ := Ownership.empty Unit
  have rest := rest_start (alloc.vec.Vec.deref summary.detected)
  rw [deref_val] at rest
  have knows (k) : Ownership.Entry t k 0#usize () ↔ k ∈ ([] : List graph.Name) := by
    rw [←none k 0#usize ()]
    simp
  rw [closed,start,bind_ok]
  have get : f.summary id = .ok summary := by simp [Facts.summary,fetch,stored]
  simp only [get,bind_ok,core.slice.Slice.iter]
  exact loop order rest ok knows (by rw [empty,List.length_nil,Nat.zero_add]; exact summary.detected.property) r

/- Invert the extracted loop. A return supplies its own occurrence
decisions. Even a name that will be diagnosed later is absent from the
deduplication index at an earlier provisional occurrence. -/
set_option maxHeartbeats 2400000 in
private theorem observed (rest : Rest i ns) (ok : Ownership.Aligned t)
    (knows : ∀ k, Ownership.Entry t k 0#usize () ↔ k ∈ seen)
    (room : t.entries.val.length + ns.length ≤ Usize.max) {r : reports.Reports}
    (call : closed_loop i g s f map id prior c t = .ok (r,z)) :
    ∃ trace, Order g s f map id ns c seen trace z := by
  induction ns generalizing i t c seen prior with
  | nil =>
    rw [closed_loop,exhausted rest,bind_ok] at call
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact ⟨[],.done⟩
  | cons n ns ih =>
    obtain ⟨j,next,tail⟩ := more rest
    have smaller : t.entries.val.length + ns.length ≤ Usize.max := by
      simp only [List.length_cons] at room
      omega
    by_cases ignored : Ignored g s f n
    · rw [skip next ignored] at call
      obtain ⟨trace,order⟩ := ih tail ok knows smaller call
      exact ⟨trace,.skip ignored order⟩
    rw [closed_loop,next,bind_ok] at call
    obtain ⟨e,get,call⟩ := returned call
    have stored := (Admit.expr_iff ..).mp get
    have use : ∃ key, e.term = .Read key := by
      by_contra no
      exact ignored (.other stored (fun k eq => no ⟨k,eq⟩))
    obtain ⟨key,spelling⟩ := use
    simp only [spelling] at call
    obtain ⟨o,site,call⟩ := returned call
    cases o with
    | none => exact (ignored (.detached stored spelling site)).elim
    | some occ =>
      have away : occ.in_open = false := Bool.eq_false_iff.mpr
        (fun yes => ignored (.opening stored spelling site yes))
      have place : s.sites.val[n.val]? = some (some occ) := by
        cases found : s.sites.val[n.val]? <;> simp [scope.Scopes.site,fetch,found] at site ⊢
        exact site
      simp only [away,Bool.false_eq_true,↓reduceIte] at call
      obtain ⟨ref,read,call⟩ := returned call
      have bound : f.references.val[n.val]? = some ref := by
        cases found : f.references.val[n.val]? <;> simp [Facts.reference,fetch,found] at read ⊢
        exact read
      have absent : ref.resolution = .Missing := by
        by_contra other
        exact ignored (.known stored spelling site away bound other)
      simp only [absent,bind_ok,↓reduceIte] at call
      obtain ⟨edge,fallback,call⟩ := returned call
      let u : Use g s f n key edge := ⟨e,stored,spelling,occ,place,away,ref,bound,absent,fallback⟩
      by_cases repeated : key ∈ seen
      · simp only [lookup ok knows,repeated,↓reduceIte,bind_ok,core.option.Option.is_none] at call
        obtain ⟨trace,order⟩ := ih tail ok knows smaller call
        exact ⟨trace,.repeated u repeated order⟩
      have fresh : key ∉ seen := repeated
      simp only [lookup ok knows,fresh,↓reduceIte,bind_ok,core.option.Option.is_none] at call
      obtain ⟨active,part,call⟩ := returned call
      cases active with
      | false =>
        obtain ⟨trace,order⟩ := ih tail ok knows smaller call
        exact ⟨trace,.wait u fresh (.inactive part) order⟩
      | true =>
        obtain ⟨⟨settled,d⟩,miss,call⟩ := returned call
        cases settled with
        | false =>
          obtain ⟨trace,order⟩ := ih tail ok knows smaller call
          exact ⟨trace,.wait u fresh (.provisional part miss) order⟩
        | true =>
          obtain ⟨⟨answer,k⟩,gain,call⟩ := returned call
          cases answer with
          | false =>
            obtain ⟨trace,order⟩ := ih tail ok knows smaller call
            exact ⟨trace,.wait u fresh (.lookup part miss gain) order⟩
          | true =>
            obtain ⟨_,added,aligned,keep,bound⟩ := insert ok knows fresh room
            simp only [uncurry_apply_pair,↓reduceIte,added,bind_ok] at call
            obtain ⟨_,_,call⟩ := returned call
            obtain ⟨trace,order⟩ := ih tail aligned keep bound call
            exact ⟨_,.first u fresh (.lookup part miss gain) order⟩

theorem history {r} (call : closed g s f map id prior c = .ok (r,z)) :
    ∃ summary trace, f.summaries.val[id.val]? = some summary ∧
      Order g s f map id summary.detected.val c [] trace z ∧
      (trace.map (·.key)).Nodup ∧ replay id z trace prior = .ok (r,z) := by
  have ran := call
  obtain ⟨t,start,ok,empty,none⟩ := Ownership.empty Unit
  rw [closed,start,bind_ok] at ran
  obtain ⟨summary,get,ran⟩ := returned ran
  have stored : f.summaries.val[id.val]? = some summary := by
    cases found : f.summaries.val[id.val]? <;> simp [Facts.summary,fetch,found] at get ⊢
    exact get
  have rest := rest_start (alloc.vec.Vec.deref summary.detected)
  rw [deref_val] at rest
  have knows (k) : Ownership.Entry t k 0#usize () ↔ k ∈ ([] : List graph.Name) := by
    rw [←none k 0#usize ()]
    simp
  simp only [core.slice.Slice.iter,bind_ok] at ran
  obtain ⟨trace,order⟩ := observed rest ok knows (by simp [empty]) ran
  rw [closed_order stored order] at call
  exact ⟨summary,trace,stored,order,(unique order).1,call⟩

end RustM4.FirstUse
