import Proofs.M4.Visit
import Proofs.M4.Index
import Proofs.M4.Weights

/-! Eager acquisition is independent of every later error count. A
well-spelled target is checked against the registered authority. On an
uncached, inactive hit it is the frozen syntax bit, depth, request count and
remaining nesting allowance that decide whether the host response will be consumed. -/

namespace RustM4.Loading

open Aeneas.Std katlang_kernel

abbrev Target := modules.acquire.Target
abbrev Request := modules.acquire.Request

def NewTarget (l : Loader) (target : Target) : Prop :=
  l.active.val[target.index.val]? ≠ some true ∧
  ∀ unit, l.cached.val[target.index.val]? ≠ some (some unit)

/-- A report about a directive of an imported module stands at the
directive of the submitted document which led to that module. -/
def origin (l : Loader) (c : Context) (x : Load) : Option graph.Site :=
  if c.owner = 0#usize then x.site else
    match l.state.sources.val[c.owner.val - 1]? with
    | none => x.site
    | some source => source.load

theorem placed (l : Loader) (c : Context) (x : Load) :
    modules.acquire.Loader.place l c x = .ok (origin l c x) := by
  by_cases h : c.owner = 0#usize
  · simp [modules.acquire.Loader.place,modules.source.Modules.source,origin,h]
  cases hit : l.state.sources.val[c.owner.val - 1]? <;>
    simp [modules.acquire.Loader.place,modules.source.Modules.source,origin,h,lift,fetch,
      RustM3.sub_val,hit]

theorem eager (l : Loader) (g : graph.Graph) (inputs : modules.source.Inputs)
    (c : Context) (x : Load) (n : graph.Name) (target : Target)
    (now : x.branch = none) (static : x.form = .Static n)
    (table : Ownership.Aligned l.targets)
    (registered : Ownership.Entry l.targets n 0#usize target)
    (fresh : NewTarget l target) (syntaxOK : l.state.syntax_blocked = false)
    (reports : reports.Reports) :
    modules.acquire.Loader.visit l g reports inputs c x =
      modules.acquire.Loader.fetch l g reports inputs ⟨target,x,c,origin l c x⟩ := by
  obtain ⟨out,get,eq⟩ := Ownership.indexed table n 0#usize
  have found := (eq target).mpr registered
  rw [found] at get
  have state : modules.acquire.Loader.is_active l target.index = .ok false := by
    simp only [modules.acquire.Loader.is_active,fetch,RustM2.deref_val,bind_ok]
    cases h : l.active.val[target.index.val]? with
    | none => rfl
    | some a => cases a <;> first | rfl | exact (fresh.1 h).elim
  simp [modules.acquire.Loader.visit,modules.acquire.Loader.spelling,now,static,
    core.option.Option.is_some,placed,get,state,fetch]
  cases h : l.cached.val[target.index.val]? with
  | none => simp [syntaxOK]
  | some unit =>
    cases unit with
    | none => simp [syntaxOK]
    | some u => exact (fresh.2 u h).elim

theorem depth (l : Loader) (g : graph.Graph) (inputs : modules.source.Inputs)
    (r : Request) (n : reports.Reports) (deep : l.limits.depth.val ≤ r.context.depth.val) :
    modules.acquire.Loader.fetch l g n inputs r =
    (do
      let (v,q) ← modules.acquire.Loader.refuse l n r.site (.Depth r.target.url l.limits.depth)
      Result.ok (v,g,q)) := by
  rw [modules.acquire.Loader.fetch,ite_eq_left (show r.context.depth ≥ l.limits.depth by
    simpa [UScalar.le_equiv] using deep)]

theorem count (l : Loader) (g : graph.Graph) (inputs : modules.source.Inputs)
    (r : Request) (n : reports.Reports) (ok : r.context.depth.val < l.limits.depth.val)
    (full : l.limits.count.val ≤ l.state.requests.val.length) :
    modules.acquire.Loader.fetch l g n inputs r =
    (do
      let (v,q) ← modules.acquire.Loader.refuse l n r.site (.Count r.target.url l.limits.count)
      Result.ok (v,g,q)) := by
  rw [modules.acquire.Loader.fetch,ite_eq_right (show ¬r.context.depth ≥ l.limits.depth by
    simp [UScalar.le_equiv,ok]),ite_eq_left (show alloc.vec.Vec.len l.state.requests ≥ l.limits.count by
      simpa [UScalar.le_equiv] using full)]

def held (r : Request) : Nat := r.context.base.val + r.literal.level.val + 4

def nested (p : reader.Profile) (r : Request) (o : Option modules.acquire.Room) : Prop :=
  match p with
  | .Native => ∃ a, o = some a ∧ a.profile = .Native ∧ a.height.val = 640
  | _ =>
    let used := (2 * held r + 2) / 3
    if 376 < used then o = none
    else ∃ a u, o = some a ∧ a.profile = .Nested u ∧ u.val = used ∧ a.height.val = 640 - held r

theorem nesting (p : reader.Profile) (r : Request) :
    ∃ i o, modules.acquire.Request.held r = .ok i ∧
      modules.acquire.Room.under p i = .ok o ∧ nested p r o := by
  let i := core.num.Usize.saturating_add
    (core.num.Usize.saturating_add r.context.base r.literal.level) 4#usize
  have amount : modules.acquire.Request.held r = .ok i := by
    simp [modules.acquire.Request.held,i,lift]
  let k := core.num.Usize.saturating_add (core.num.Usize.saturating_add i i) 2#usize
  obtain ⟨u,div,eq⟩ := RustBinder.total (Usize.div_spec k (y := 3#usize) (by simp))
  have large : 1132 ≤ Usize.max := by scalar_tac
  have measured : u.val = min Usize.max (2 * held r + 2) / 3 := by
    rw [eq]
    simp [k,i,held,Structural.saturated]
    omega
  have over : 376 < u.val ↔ 376 < (2 * held r + 2) / 3 := by omega
  have limit : (core.num.Usize.saturating_sub reader.REFERENCE 8#usize).val = 376 := by
    simp [RustM3.sub_val,reader.REFERENCE]
  have height : u.val ≤ 376 →
      (core.num.Usize.saturating_sub preflight.RAW_DEPTH i).val = 640 - held r := by
    intro low
    unfold held at measured ⊢
    simp [RustM3.sub_val,preflight.RAW_DEPTH,i,Structural.saturated]
    omega
  unfold k at div
  cases p with
  | Native => exact ⟨i,some ⟨.Native,preflight.RAW_DEPTH⟩,amount,by simp [modules.acquire.Room.under],by simp [nested,preflight.RAW_DEPTH]⟩
  | Reference | Nested =>
    by_cases deep : 376 < u.val
    · exact ⟨i,none,amount,by simp [modules.acquire.Room.under,lift,div,UScalar.lt_equiv,limit,deep],
        by simp [nested,over.mp deep]⟩
    have low := Nat.le_of_not_gt deep
    exact ⟨i,some ⟨.Nested u,core.num.Usize.saturating_sub preflight.RAW_DEPTH i⟩,
      amount,by simp [modules.acquire.Room.under,lift,div,UScalar.lt_equiv,limit,deep],
      by simp [nested,mt over.mpr deep,height low];omega⟩

theorem request (l : Loader) (g : graph.Graph) (inputs : modules.source.Inputs)
    (r : Request) (n : reports.Reports) (ok : r.context.depth.val < l.limits.depth.val)
    (space : l.state.requests.val.length < l.limits.count.val)
    (resource : modules.source.Resource)
    (registered : inputs.resources.val[r.target.index.val]? = some resource) :
    ∃ o, nested l.profile r o ∧
      match o with
      | none => modules.acquire.Loader.fetch l g n inputs r = (do
          let (v,q) ← modules.acquire.Loader.refuse l n r.site (.Nested r.target.url)
          .ok (v,g,q))
      | some cap =>
          ∃ v : alloc.vec.Vec graph.Name, v.val = l.state.requests.val ++ [r.target.url] ∧
            modules.acquire.Loader.fetch l g n inputs r =
            (let sent := {l with state := {l.state with requests := v}}
             match resource.response with
             | .Source text => modules.acquire.Loader.accept sent g n r cap (alloc.vec.Vec.deref text)
             | .Cancelled => .ok ({sent with state := {sent.state with cancelled := true}},g,n)
             | .Failed detail => do
              let (e,names) ← graph.Names.intern g.names (alloc.vec.Vec.deref detail)
              let (v',n') ← modules.acquire.Loader.refuse sent n r.site (.Fetch r.target.url e)
              Result.ok (v',{g with names},n')) := by
  have room : l.state.requests.val.length < Usize.max := by
    have upper : l.limits.count.val ≤ Usize.max := by
      simp only [Usize.max,Usize.numBits]
      exact Nat.le_sub_one_of_lt l.limits.count.hBounds
    omega
  obtain ⟨v,push,eq⟩ := RustM2.push l.state.requests r.target.url room
  have a : ¬r.context.depth ≥ l.limits.depth := by simp [UScalar.le_equiv,ok]
  have b : ¬alloc.vec.Vec.len l.state.requests ≥ l.limits.count := by simp [UScalar.le_equiv,space]
  obtain ⟨i,o,amount,under,measured⟩ := nesting l.profile r
  refine ⟨o,measured,?_⟩
  cases o with
  | none => simp only [modules.acquire.Loader.fetch,a,b,ite_false,amount,under,bind_ok]
  | some cap =>
    refine ⟨v,eq,?_⟩
    simp only [modules.acquire.Loader.fetch,a,b,ite_false,amount,under,push,bind_ok,fetch,
      RustM2.deref_val,registered]
    cases resource.response <;> rfl

end RustM4.Loading
