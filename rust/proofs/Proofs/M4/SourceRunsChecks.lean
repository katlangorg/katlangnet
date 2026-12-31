import Proofs.M4.SourceRunsLook

/-! Checks shared by the example clauses. Each check walks a result with the
reading steps. Its lemma states the facts that a passed check gives. -/

open Aeneas Aeneas.Std Result

set_option backward.match.sparseCases false

namespace RustM4.SourceRuns

open katlang_kernel

namespace Look

/-! ### Names, members, rows and nodes -/

def same (a b : Slice U16) : Result Bool := core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU16 a b

private theorem same_ok {a b : Slice U16} (h : same a b = ok true) : a.val = b.val := by
  have cmp : ∀ x y, WP.spec (core.cmp.PartialEqU16.ne x y) (fun n => n = true ↔ ¬x = y) := by
    intro x y
    change WP.spec (.ok (decide (¬ x = y))) _
    simp [WP.spec_ok]
  obtain ⟨b',run,eq⟩ := RustBinder.total
    (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU16 a b cmp)
  cases Result.ok_injective (h.symm.trans run)
  rw [eq.mp rfl]

def spells (g : graph.Graph) (n : graph.Name) (t : Slice U16) : Result Unit := do
  let w ← nth g.names.words n
  match w with
  | .Text v => do
    let b ← same (alloc.vec.Vec.deref v) t
    massert (b = true)
  | .Holder _ _ => fail .panic
  | .Hole _ _ => fail .panic

theorem spelled_ok {g : graph.Graph} {n : graph.Name} {t : Slice U16} {u : Unit} (h : spells g n t = ok u)
    {s : String} (k : t.val = RustM2.Encoding.units s) : Required.word g n s := by
  simp only [spells,bind_iff,nth_iff] at h
  obtain ⟨w,h1,h2⟩ := h
  cases w with
  | Text v =>
    simp only [bind_iff,massert_iff] at h2
    obtain ⟨b,e,rfl⟩ := h2
    have e := same_ok e
    change g.names.words.val[n.val]?.map Words.label = _
    rw [h1,← k,← e,alloc.vec.Vec.deref,Slice.from_val]
    rfl
  | Holder => exact absurd h2 fail_not_ok
  | Hole => exact absurd h2 fail_not_ok

/-- The declaration at position `i` of a body. -/
def member (g : graph.Graph) (owner : graph.Instance) (i : Usize) (t : Slice U16) :
    Result (graph.Member × graph.Instance) := do
  let b ← nth g.bodies owner
  let key ← nth b.properties i
  let p ← nth g.members key
  massert (p.owner = owner)
  spells g p.name t
  ok (key,p.body)

theorem member_ok {g : graph.Graph} {owner : graph.Instance} {i : Usize} {t : Slice U16}
    {r : graph.Member × graph.Instance} (h : member g owner i t = ok r)
    {s : String} (k : t.val = RustM2.Encoding.units s) : Required.member g owner s r.1 r.2 := by
  simp only [member,bind_iff,nth_iff,massert_iff] at h
  obtain ⟨b,h1,key,h2,p,h3,_,h4,_,h5,h6⟩ := h
  cases Result.ok_injective h6
  exact ⟨b,p,h1,List.mem_of_getElem? h2,h3,h4,rfl,spelled_ok h5 k⟩

def single (g : graph.Graph) (i : graph.Rows) : Result graph.Node := do
  let xs ← nth g.rows i
  lone xs

theorem single_ok {g : graph.Graph} {i : graph.Rows} {n : graph.Node} (h : single g i = ok n) :
    Required.single g i n := by
  simp only [single,bind_iff,nth_iff,lone_iff] at h
  exact h

def term (g : graph.Graph) (n : graph.Node) : Result graph.Term := do
  let e ← nth g.nodes n
  ok e.term

theorem term_ok {g : graph.Graph} {n : graph.Node} {t : graph.Term} (h : term g n = ok t) :
    Required.term g n t := by
  simp only [term,bind_iff,nth_iff] at h
  obtain ⟨e,h1,h2⟩ := h
  exact ⟨e,h1,Result.ok_injective h2⟩

/-- A written dot edge without arguments. -/
def dotted (t : graph.Term) : Result (graph.Node × graph.Name × graph.Site × graph.Node) :=
  match t with
  | .Dot r f (some s) none e => ok (r,f,s,e)
  | _ => fail .panic

theorem dotted_ok {t : graph.Term} {r : graph.Node × graph.Name × graph.Site × graph.Node}
    (h : dotted t = ok r) : t = .Dot r.1 r.2.1 (some r.2.2.1) none r.2.2.2 := by
  unfold dotted at h
  split at h
  · cases Result.ok_injective h; rfl
  · exact absurd h fail_not_ok

def read (t : graph.Term) : Result graph.Name :=
  match t with
  | .Read n => ok n
  | _ => fail .panic

theorem read_ok {t : graph.Term} {n : graph.Name} (h : read t = ok n) : t = .Read n := by
  unfold read at h
  split at h
  · cases Result.ok_injective h; rfl
  · exact absurd h fail_not_ok

def written (o : overlay.Origin) : Result graph.Node :=
  match o with
  | .Written n => ok n
  | _ => fail .panic

theorem written_ok {o : overlay.Origin} {n : graph.Node} (h : written o = ok n) : o = .Written n := by
  unfold written at h
  split at h
  · cases Result.ok_injective h; rfl
  · exact absurd h fail_not_ok

def always (r : structure.Route) : Result Unit :=
  match r with
  | .Extension .Always => ok ()
  | _ => fail .panic

theorem always_ok {r : structure.Route} {u : Unit} (h : always r = ok u) : r = .Extension .Always := by
  unfold always at h
  split at h
  · rfl
  · exact absurd h fail_not_ok

def missing (r : structure.Resolution) : Result Unit :=
  match r with
  | .Missing => ok ()
  | _ => fail .panic

theorem missing_ok {r : structure.Resolution} {u : Unit} (h : missing r = ok u) : r = .Missing := by
  unfold missing at h
  split at h
  · rfl
  · exact absurd h fail_not_ok

/-! ### Reports -/

/-- A detection error at these units of the root source. -/
def detected (n : reports.Notice) (s e : Usize) : Result reports.detection.Issue :=
  match n with
  | ⟨.Detection,some ⟨u,⟨a,b⟩⟩,.Detection i,.Error⟩ => do
    massert (u = 0#usize)
    massert (a = s)
    massert (b = e)
    ok i
  | _ => fail .panic

private theorem detected_ok {n : reports.Notice} {s e : Usize} {i : reports.detection.Issue}
    (h : detected n s e = ok i) : n = ⟨.Detection,some ⟨0#usize,⟨s,e⟩⟩,.Detection i,.Error⟩ := by
  unfold detected at h
  split at h
  · simp only [bind_iff,massert_iff] at h
    obtain ⟨_,rfl,_,rfl,_,rfl,h⟩ := h
    cases Result.ok_injective h; rfl
  · exact absurd h fail_not_ok

/-- A place in the root source. -/
def sited (x : graph.Site) (s e : Usize) : Result Unit := do
  massert (x.unit = 0#usize)
  massert (x.span.start = s)
  massert (x.span.end = e)

theorem sited_ok {x : graph.Site} {s e : Usize} {u : Unit} (h : sited x s e = ok u) :
    x = ⟨0#usize,⟨s,e⟩⟩ := by
  obtain ⟨y,⟨a,b⟩⟩ := x
  simp only [sited,bind_iff,massert_iff] at h
  obtain ⟨_,rfl,_,rfl,rfl⟩ := h
  rfl

def undeclared (i : reports.detection.Issue) : Result (graph.Instance × graph.Name × Option graph.Node) :=
  match i with
  | .Undeclared o f e => ok (o,f,e)
  | _ => fail .panic

theorem undeclared_ok {i : reports.detection.Issue} {r : graph.Instance × graph.Name × Option graph.Node}
    (h : undeclared i = ok r) : i = .Undeclared r.1 r.2.1 r.2.2 := by
  unfold undeclared at h
  split at h
  · cases Result.ok_injective h; rfl
  · exact absurd h fail_not_ok

def ambiguous (i : reports.detection.Issue) : Result (graph.Name × graph.Instance) :=
  match i with
  | .Ambiguous f o => ok (f,o)
  | _ => fail .panic

theorem ambiguous_ok {i : reports.detection.Issue} {r : graph.Name × graph.Instance}
    (h : ambiguous i = ok r) : i = .Ambiguous r.1 r.2 := by
  unfold ambiguous at h
  split at h
  · cases Result.ok_injective h; rfl
  · exact absurd h fail_not_ok

def unbound (i : reports.detection.Issue) : Result Unit :=
  match i with
  | .UnboundLoad => ok ()
  | _ => fail .panic

theorem unbound_ok {i : reports.detection.Issue} {u : Unit} (h : unbound i = ok u) : i = .UnboundLoad := by
  unfold unbound at h
  split at h
  · rfl
  · exact absurd h fail_not_ok

/-- The name of a marker that does nothing: `true` stands for an enclosing owner. -/
def graced (i : reports.detection.Issue) (enclosing : Bool) : Result graph.Name :=
  match i with
  | .Grace f .Enclosing => do
    massert (enclosing = true)
    ok f
  | .Grace f .Opened => do
    massert (enclosing = false)
    ok f
  | _ => fail .panic

theorem graced_ok {i : reports.detection.Issue} {b : Bool} {f : graph.Name} (h : graced i b = ok f) :
    i = .Grace f (if b then .Enclosing else .Opened) := by
  unfold graced at h
  split at h
  · simp only [bind_iff,massert_iff] at h
    obtain ⟨_,rfl,h⟩ := h
    cases Result.ok_injective h; rfl
  · simp only [bind_iff,massert_iff] at h
    obtain ⟨_,rfl,h⟩ := h
    cases Result.ok_injective h; rfl
  · exact absurd h fail_not_ok

/-- The one report of a refused program. -/
def located (a : Analysis) (ls : List reports.Notice) (s e : Usize) : Result reports.detection.Issue := do
  absent a.admission
  let n ← one ls
  detected n s e

theorem located_ok {a : Analysis} {cap : Nat} {ls : List reports.Notice} {s e : Usize}
    {i : reports.detection.Issue} (h : located a ls s e = ok i)
    (sum : Reporting.Summary a.reports [] ls (min cap 1000)) {start width : Nat}
    (hs : s.val = start) (he : e.val = start + width) : Required.LocatedError a cap start width i := by
  simp only [located,bind_iff,absent_iff,one_iff] at h
  obtain ⟨_,h1,n,rfl,h2⟩ := h
  cases detected_ok h2
  exact ⟨h1,_,rfl,hs,he,sum⟩

def admitted (o : Option admission.Verdict) : Result Unit :=
  match o with
  | some .Admitted => ok ()
  | _ => fail .panic

theorem admitted_ok {o : Option admission.Verdict} {u : Unit} (h : admitted o = ok u) :
    o = some .Admitted := by
  unfold admitted at h
  split at h
  · rfl
  · exact absurd h fail_not_ok

/-! ### Loading -/

/-- Nothing was requested, and the source has no error. -/
def idle (a : Analysis) (es : List diagnostics.Diagnostic) (published : Bool) : Result Unit := do
  massert (a.document.diagnostics.errors = 0#usize)
  massert (a.modules.enabled = true)
  empty a.modules.requests
  empty a.modules.splices
  massert (a.modules.published = published)
  nil es

theorem idle_ok {a : Analysis} {es : List diagnostics.Diagnostic} {p : Bool} {u : Unit}
    (h : idle a es p = ok u) :
    a.document.diagnostics.errors.val = 0 ∧ a.modules.enabled = true ∧ a.modules.requests.val = [] ∧
      a.modules.splices.val = [] ∧ a.modules.published = p ∧ es = [] := by
  simp only [idle,bind_iff,massert_iff,empty_iff,nil_iff] at h
  obtain ⟨_,h1,_,h2,_,h3,_,h4,_,h5,h6⟩ := h
  exact ⟨by rw [h1]; rfl,h2,h3,h4,h5,h6⟩

end Look

/-! ## The submitted host values -/

noncomputable def limits' : KernelRuns.modules.source.Limits := ⟨64,256,8388608⟩
noncomputable def policy' : KernelRuns.budget.Policy := ⟨1073741824,none⟩
/-- A table without a resource. -/
noncomputable def bare' : KernelRuns.modules.source.Inputs := ⟨Vect.empty,limits'⟩
/-- A table with one resource. -/
noncomputable def table' (url text : List Nat) : KernelRuns.modules.source.Inputs :=
  ⟨Vect.of [⟨Vect.of url,Vect.empty,.Source (Vect.of text)⟩],limits'⟩

theorem limits_same : KernelRuns.modules.source.Limits.same limits' ⟨64#usize,256#usize,8388608#usize⟩ :=
  .mk 64 64#usize rfl 256 256#usize rfl 8388608 8388608#usize rfl

theorem policy_same : KernelRuns.budget.Policy.same policy' ⟨1073741824#usize,none⟩ :=
  .mk 1073741824 1073741824#usize rfl _ _ .none

theorem operations : ∃ ops : Slice prelude.Operation, ops.val = [] ∧
    Slc KernelRuns.prelude.Operation.same Vect.empty ops :=
  ⟨Slice.from [] (Nat.zero_le _),Slice.from_val _ _,by
    change Lists _ _ (Slice.from [] _).val
    rw [Slice.from_val]; exact Lists.of .nil⟩

theorem vector {α' α : Type} {R : α' → α → Prop} {l' : List α'} {l : List α} (h : Items R l' l)
    (small : l'.length ≤ 4294967295) : ∃ v : alloc.vec.Vec α, v.val = l ∧ Vec R (Vect.of l') v := by
  have room : l.length ≤ Usize.max := by
    rw [← h.length]
    rcases System.Platform.numBits_eq with w | w <;> simp [Usize.max,Usize.numBits,w] <;> omega
  refine ⟨alloc.vec.Vec.from l room,alloc.vec.Vec.from_val _ _,?_⟩
  change Lists R _ (alloc.vec.Vec.from l room).val
  rw [alloc.vec.Vec.from_val]; exact Lists.of h

private theorem bare_table : ∃ table : modules.source.Inputs, table.resources.val = [] ∧
    table.limits = ⟨64#usize,256#usize,8388608#usize⟩ ∧ KernelRuns.modules.source.Inputs.same bare' table := by
  obtain ⟨v,e,k⟩ := vector (R := KernelRuns.modules.source.Resource.same) .nil (by decide)
  exact ⟨⟨v,_⟩,e,rfl,.mk _ _ k _ _ limits_same⟩

private theorem one_table {url text : String} {u t : List Nat} (hu : Spelled url u) (ht : Spelled text t)
    (su : u.length ≤ 4294967295) (st : t.length ≤ 4294967295) :
    ∃ (table : modules.source.Inputs) (resource : modules.source.Resource),
      table.resources.val = [resource] ∧ table.limits = ⟨64#usize,256#usize,8388608#usize⟩ ∧
      Required.Provided resource url text ∧
      KernelRuns.modules.source.Inputs.same (table' u t) table := by
  obtain ⟨vu,eu,ku⟩ := stored hu su
  obtain ⟨vt,et,kt⟩ := stored ht st
  obtain ⟨va,ea,ka⟩ := vector (R := Vec Num) .nil (by decide)
  have one : KernelRuns.modules.source.Resource.same
      ⟨Vect.of u,Vect.empty,.Source (Vect.of t)⟩ ⟨vu,va,.Source vt⟩ :=
    .mk _ _ ku _ _ ka _ _ (.Source _ _ kt)
  obtain ⟨v,e,k⟩ := vector (.cons _ _ one _ _ .nil) (Nat.le_of_ble_eq_true rfl)
  exact ⟨⟨v,_⟩,_,e,rfl,⟨eu,ea,vt,rfl,et⟩,.mk _ _ k _ _ limits_same⟩

/-- The analysis of a text with a table, in the copy. -/
noncomputable def loading (text : List Nat) (c : Nat) (table : KernelRuns.modules.source.Inputs) :
    Option KernelRuns.Analysis :=
  KernelRuns.with_modules (Vect.of text) c .Native Vect.empty policy' (some table)

theorem loading_same {l : List Nat} {t : Slice U16} (ht : Slc Num (Vect.of l) t) (cap : Usize)
    {ops : Slice prelude.Operation} (ho : Slc KernelRuns.prelude.Operation.same Vect.empty ops)
    {i' : KernelRuns.modules.source.Inputs} {i : modules.source.Inputs}
    (hi : KernelRuns.modules.source.Inputs.same i' i) :
    Runs KernelRuns.Analysis.same (loading l cap.val i')
      (with_modules t cap .Native ops ⟨1073741824#usize,none⟩ (some i)) :=
  KernelRuns.with_modules.same _ _ ht _ _ rfl _ _ .Native _ _ ho _ _ policy_same _ _ (.some _ _ hi)

/-! ## A second run: the selected clause -/

/-- Check a result, select the clause it names, and check that result. -/
noncomputable def chosen {γ : Type} (r : Option KernelRuns.Analysis) (t : Check' Nat)
    (table : KernelRuns.modules.source.Inputs) (u : Nat → Check' γ) : Option ((Nat × Nat) × (Nat × Nat)) :=
  @Option.rec _ (fun _ => Option ((Nat × Nat) × (Nat × Nat))) none (fun a =>
    @Option.rec _ (fun _ => Option ((Nat × Nat) × (Nat × Nat))) none (fun y =>
      @Option.rec _ (fun _ => Option ((Nat × Nat) × (Nat × Nat))) none (fun q =>
        @Option.rec _ (fun _ => Option ((Nat × Nat) × (Nat × Nat))) none (fun q =>
          some (((KernelRuns.Look.sources a).capacity,(KernelRuns.Look.notices a).capacity),q))
          (seen q (u y)))
        (KernelRuns.materialization.select_clause a y table))
      (t a (KernelRuns.Look.sources a).history.reverse (KernelRuns.Look.notices a).early.reverse
        (KernelRuns.Look.notices a).late.reverse)) r

end RustM4.SourceRuns

namespace RustM4.SourceRuns

open katlang_kernel

theorem number (n : Nat) (small : n ≤ 4294967295) : ∃ x : Usize, x.val = n := by
  have room : n < 2 ^ UScalarTy.Usize.numBits := by
    rcases System.Platform.numBits_eq with w | w <;> simp [UScalarTy.numBits,w] <;> omega
  exact ⟨UScalar.ofNatCore n room,rfl⟩

/-- A check on a run without a resource gives the clause for one text. -/
theorem bare_case {s : String} {l : List Nat} (hl : Spelled s l) (small : l.length ≤ 4294967295)
    {β' β : Type} {R : β' → β → Prop} {t' : Check' β'} {t : Check β} (agree : Agrees R t' t) (cap : Usize)
    (run : seen (loading l cap.val bare') t' = some (least cap.val 1000,least cap.val 1000))
    {P : Analysis → Prop} (post : ∀ a y, Shown a cap.val t y → P a) :
    ∃ t : RustM3.Units, ∃ ops : Slice prelude.Operation, ∃ table : modules.source.Inputs, ∃ a,
      t.val = RustM2.Encoding.units s ∧
      ops.val = [] ∧ table.resources.val = [] ∧ table.limits = ⟨64#usize,256#usize,8388608#usize⟩ ∧
      with_modules t cap .Native ops ⟨1073741824#usize,none⟩ (some table) = .ok a ∧ P a := by
  obtain ⟨x,hx,sx⟩ := submitted hl small
  obtain ⟨ops,ho,so⟩ := operations
  obtain ⟨table,e1,e2,st⟩ := bare_table
  obtain ⟨a,y,r,shown⟩ := seen_same (loading_same sx cap so st) agree run
  exact ⟨x,ops,table,a,hx,ho,e1,e2,r,post a y shown⟩

end RustM4.SourceRuns

namespace RustM4.SourceRuns

open katlang_kernel

/-- A check on a run with one resource gives the clause for one text. -/
theorem table_case {s : String} {l : List Nat} (hl : Spelled s l) (small : l.length ≤ 4294967295)
    {url text : String} {u k : List Nat} (hu : Spelled url u) (su : u.length ≤ 4294967295)
    (hk : Spelled text k) (sk : k.length ≤ 4294967295)
    {β' β : Type} {R : β' → β → Prop} {t' : Check' β'} {t : Check β} (agree : Agrees R t' t) (cap : Usize)
    (run : seen (loading l cap.val (table' u k)) t' = some (least cap.val 1000,least cap.val 1000))
    {P : Analysis → Prop} (post : ∀ a y, Shown a cap.val t y → P a) :
    ∃ t : RustM3.Units, ∃ ops : Slice prelude.Operation, ∃ table : modules.source.Inputs,
    ∃ resource a,
      t.val = RustM2.Encoding.units s ∧
      ops.val = [] ∧ table.resources.val = [resource] ∧ table.limits = ⟨64#usize,256#usize,8388608#usize⟩ ∧
      Required.Provided resource url text ∧
      with_modules t cap .Native ops ⟨1073741824#usize,none⟩ (some table) = .ok a ∧ P a := by
  obtain ⟨x,hx,sx⟩ := submitted hl small
  obtain ⟨ops,ho,so⟩ := operations
  obtain ⟨table,resource,e1,e2,e3,st⟩ := one_table hu hk su sk
  obtain ⟨a,y,r,shown⟩ := seen_same (loading_same sx cap so st) agree run
  exact ⟨x,ops,table,resource,a,hx,ho,e1,e2,e3,r,post a y shown⟩

/-- Check a result, select the clause it names, and check that result. -/
private theorem chosen_same {r' : Option KernelRuns.Analysis} {r : Result Analysis}
    (h : Runs KernelRuns.Analysis.same r' r) {t' : Check' Nat} {t : Check graph.Instance}
    (agree : Agrees Num t' t) {i' : KernelRuns.modules.source.Inputs} {i : modules.source.Inputs}
    (hi : KernelRuns.modules.source.Inputs.same i' i) {γ' γ : Type} {S : γ' → γ → Prop}
    {u' : Nat → Check' γ'} {u : graph.Instance → Check γ}
    (next : ∀ y' y, Num y' y → Agrees S (u' y') (u y)) {cap : Nat}
    (run : chosen r' t' i' u' = some ((least cap 1000,least cap 1000),(least cap 1000,least cap 1000))) :
    ∃ a y b z, r = .ok a ∧ Shown a cap t y ∧ materialization.select_clause a y i = .ok (some b) ∧
      Shown b cap (u y) z := by
  unfold chosen at run
  cases r' with
  | none => cases run
  | some a' =>
    obtain ⟨a,e,s⟩ := h a' rfl
    obtain ⟨ds,kd⟩ := KernelRuns.Look.sources.same _ _ s
    obtain ⟨es,ls,kr⟩ := KernelRuns.Look.notices.same _ _ s
    have go := agree a' a s _ _ kd.history _ _ kr.early _ _ kr.late
    change @Option.rec _ (fun _ => Option ((Nat × Nat) × (Nat × Nat))) none _ (t' a' _ _ _) = _ at run
    cases c : t' a' (KernelRuns.Look.sources a').history.reverse (KernelRuns.Look.notices a').early.reverse
        (KernelRuns.Look.notices a').late.reverse with
    | none => rw [c] at run; cases run
    | some y' =>
      rw [c] at run
      obtain ⟨y,ey,sy⟩ := go y' c
      change @Option.rec _ (fun _ => Option ((Nat × Nat) × (Nat × Nat))) none _
        (KernelRuns.materialization.select_clause a' y' i') = _ at run
      cases c2 : KernelRuns.materialization.select_clause a' y' i' with
      | none => rw [c2] at run; cases run
      | some o' =>
        rw [c2] at run
        obtain ⟨o,eo,so⟩ := KernelRuns.materialization.select_clause.same _ _ s _ _ sy _ _ hi o' c2
        change @Option.rec _ (fun _ => Option ((Nat × Nat) × (Nat × Nat))) none _ (seen o' (u' y')) = _ at run
        cases c3 : seen o' (u' y') with
        | none => rw [c3] at run; cases run
        | some q =>
          rw [c3] at run
          have run : some (((KernelRuns.Look.sources a').capacity,(KernelRuns.Look.notices a').capacity),q) =
            some ((least cap 1000,least cap 1000),(least cap 1000,least cap 1000)) := run
          injection run with run
          injection run with left right
          injection left with c4 c5
          have shown : Shown a cap t y := by
            refine ⟨ds,es,ls,?_,?_,ey⟩
            · rw [← least_eq,← c4]; exact kd.retains
            · rw [← least_eq,← c5]; exact kr.summary
          cases so with
          | none => cases c3
          | some b' b sb =>
            obtain ⟨b2,z,eb,sz⟩ := seen_same (r := .ok b) (runs_ok _ _ _ sb) (next y' y sy) (c3.trans (by rw [right]))
            cases Result.ok_injective eb
            exact ⟨a,y,b,z,e,shown,eo,sz⟩

/-- Both checks on a run with one resource give the clause for one text. -/
theorem chosen_case {s : String} {l : List Nat} (hl : Spelled s l) (small : l.length ≤ 4294967295)
    {url text : String} {u k : List Nat} (hu : Spelled url u) (su : u.length ≤ 4294967295)
    (hk : Spelled text k) (sk : k.length ≤ 4294967295)
    {t' : Check' Nat} {t : Check graph.Instance} (agree : Agrees Num t' t) {γ' γ : Type} {S : γ' → γ → Prop}
    {v' : Nat → Check' γ'} {v : graph.Instance → Check γ}
    (next : ∀ y' y, Num y' y → Agrees S (v' y') (v y)) (cap : Usize)
    (run : chosen (loading l cap.val (table' u k)) t' (table' u k) v' =
      some ((least cap.val 1000,least cap.val 1000),(least cap.val 1000,least cap.val 1000)))
    {P : Analysis → modules.source.Inputs → Prop}
    (post : ∀ a y b z table, Shown a cap.val t y →
      materialization.select_clause a y table = .ok (some b) → Shown b cap.val (v y) z → P a table) :
    ∃ t : RustM3.Units, ∃ ops : Slice prelude.Operation, ∃ table : modules.source.Inputs,
    ∃ resource a,
      t.val = RustM2.Encoding.units s ∧
      ops.val = [] ∧ table.resources.val = [resource] ∧ table.limits = ⟨64#usize,256#usize,8388608#usize⟩ ∧
      Required.Provided resource url text ∧
      with_modules t cap .Native ops ⟨1073741824#usize,none⟩ (some table) = .ok a ∧ P a table := by
  obtain ⟨x,hx,sx⟩ := submitted hl small
  obtain ⟨ops,ho,so⟩ := operations
  obtain ⟨table,resource,e1,e2,e3,st⟩ := one_table hu hk su sk
  obtain ⟨a,y,b,z,r,shown,pick,after⟩ := chosen_same (loading_same sx cap so st) agree st next run
  exact ⟨x,ops,table,resource,a,hx,ho,e1,e2,e3,r,post a y b z table shown pick after⟩

end RustM4.SourceRuns

copy_runs RustM4.SourceRuns.Look.member RustM4.SourceRuns.Look.admitted RustM4.SourceRuns.Look.single
  RustM4.SourceRuns.Look.term RustM4.SourceRuns.Look.dotted RustM4.SourceRuns.Look.read
