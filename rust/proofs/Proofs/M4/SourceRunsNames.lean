import Proofs.M4.SourceRunsPathChecks

/-! Complete runs of small programs: an opened name, a lifted read and a padded text. -/

open Aeneas Aeneas.Std Result

set_option backward.match.sparseCases false

namespace RustM4.SourceRuns

open katlang_kernel

namespace Look

/-! ### Terms and parameters -/

def input (t : graph.Term) : Result graph.Name :=
  match t with
  | .Parameter n => ok n
  | _ => fail .panic

theorem input_ok {t : graph.Term} {n : graph.Name} (h : input t = ok n) : t = .Parameter n := by
  unfold input at h
  split at h
  · cases Result.ok_injective h; rfl
  · exact absurd h fail_not_ok

def called (t : graph.Term) : Result (graph.Node × graph.Rows) :=
  match t with
  | .Call f b => ok (f,b)
  | _ => fail .panic

private theorem called_ok {t : graph.Term} {r : graph.Node × graph.Rows} (h : called t = ok r) :
    t = .Call r.1 r.2 := by
  unfold called at h
  split at h
  · cases Result.ok_injective h; rfl
  · exact absurd h fail_not_ok

def captured (k : graph.PatternKind) : Result graph.Capture :=
  match k with
  | .Bind c => ok c
  | _ => fail .panic

theorem captured_ok {k : graph.PatternKind} {c : graph.Capture} (h : captured k = ok c) : k = .Bind c := by
  unfold captured at h
  split at h
  · cases Result.ok_injective h; rfl
  · exact absurd h fail_not_ok

def normal (m : graph.Mode) : Result Unit :=
  match m with
  | .Normal => ok ()
  | _ => fail .panic

theorem normal_ok {m : graph.Mode} {u : Unit} (h : normal m = ok u) : m = .Normal := by
  unfold normal at h
  split at h
  · rfl
  · exact absurd h fail_not_ok

/-- The one ordinary parameter of a body. -/
def parameter (g : graph.Graph) (i : graph.Instance) : Result graph.Name := do
  let b ← nth g.bodies i
  let xs ← nth g.patterns b.parameters
  let p ← lone xs
  let c ← captured p.kind
  normal c.mode
  ok c.name

private theorem parameter_ok {g : graph.Graph} {i : graph.Instance} {x : graph.Name}
    (h : parameter g i = ok x) :
    Required.parameter g i x := by
  simp only [parameter,bind_iff,nth_iff,lone_iff,ok_iff] at h
  obtain ⟨b,h1,xs,h2,p,h3,c,h4,_,h5,h6⟩ := h
  exact ⟨b,xs,p,c,h1,h2,h3,captured_ok h4,h6,normal_ok h5⟩

/-! ### An opened name -/

def opened (r : structure.Resolution) : Result (graph.Instance × graph.Member) :=
  match r with
  | .Opened i m => ok (i,m)
  | _ => fail .panic

private theorem opened_ok {r : structure.Resolution} {p : graph.Instance × graph.Member}
    (h : opened r = ok p) :
    r = .Opened p.1 p.2 := by
  unfold opened at h
  split at h
  · cases Result.ok_injective h; rfl
  · exact absurd h fail_not_ok

/-- `A = X + y` with `X` opened from `Lib`. -/
def provider (lib nx na ny : Slice U16) (a : Analysis) : Result Unit := do
  admitted a.admission
  let root ← given a.root
  let p ← member a.program root 0#usize lib
  let l ← member a.program p.2 0#usize nx
  let d ← member a.program root 1#usize na
  let y ← parameter a.program d.2
  spells a.program y ny
  let b ← nth a.program.bodies d.2
  let out ← single a.program b.output
  let t ← term a.program out
  let e ← plus t
  let left ← term a.program e.1
  let n ← read left
  spells a.program n nx
  let right ← term a.program e.2
  let q ← input right
  massert (q = y)
  let r ← nth a.facts.references e.1
  let o ← opened r.resolution
  massert (o.1 = root)
  massert (o.2 = l.1)

theorem provider_ok {lib nx na ny : Slice U16} {a : Analysis} {u : Unit} (h : provider lib nx na ny a = ok u)
    (k1 : lib.val = RustM2.Encoding.units "Lib") (k2 : nx.val = RustM2.Encoding.units "X")
    (k3 : na.val = RustM2.Encoding.units "A") (k4 : ny.val = RustM2.Encoding.units "y") :
    Required.Provider a := by
  simp only [provider,bind_iff,massert_iff,given_iff,nth_iff] at h
  obtain ⟨_,h1,root,h2,p,h3,l,h4,d,h5,y,h6,_,h7,b,h8,out,h9,t,h10,e,h11,left,h12,n,h13,_,h14,right,h15,q,h16,
    _,rfl,r,h17,o,h18,_,h19,h20⟩ := h
  have t1 := term_ok h10
  rw [plus_ok h11] at t1
  have t2 := term_ok h12
  rw [read_ok h13] at t2
  have t3 := term_ok h15
  rw [input_ok h16] at t3
  exact ⟨admitted_ok h1,root,p.1,p.2,l.1,l.2,d.1,d.2,q,b,out,e.1,e.2,n,r,h2,member_ok h3 k1,member_ok h4 k2,
    member_ok h5 k3,spelled_ok h7 k4,parameter_ok h6,h8,single_ok h9,t1,t2,spelled_ok h14 k2,t3,h17,
    by rw [opened_ok h18,h19,h20]⟩

/-! ### A lifted read -/

def known (s : signature.Signature) : Result signature.Key :=
  match s with
  | .Known t =>
    match t with
    | .Equation k => ok k
    | .External _ => fail .panic
  | _ => fail .panic

private theorem known_ok {s : signature.Signature} {k : signature.Key} (h : known s = ok k) :
    s = .Known (.Equation k) := by
  unfold known at h
  split at h
  · split at h
    · cases Result.ok_injective h; rfl
    · exact absurd h fail_not_ok
  · exact absurd h fail_not_ok

def outside (t : signature.Target) : Result graph.Patterns :=
  match t with
  | .External p => ok p
  | .Equation _ => fail .panic

private theorem outside_ok {t : signature.Target} {p : graph.Patterns} (h : outside t = ok p) : t =
    .External p := by
  unfold outside at h
  split at h
  · cases Result.ok_injective h; rfl
  · exact absurd h fail_not_ok

def valued (r : signature.Role) : Result Unit :=
  match r with
  | .Value => ok ()
  | _ => fail .panic

private theorem valued_ok {r : signature.Role} {u : Unit} (h : valued r = ok u) : r = .Value := by
  unfold valued at h
  split at h
  · rfl
  · exact absurd h fail_not_ok

/-- `K = Inc + 0`: the equation of `K` reads the signature of `Inc`. The result is the read. -/
def equation (owner callee : graph.Instance) (a : Analysis) : Result (signature.Key × graph.Node) := do
  let s ← nth a.selection.system.signatures owner
  let key ← known s
  let eq ← nth a.selection.system.equations key
  massert (eq.owner = owner)
  let r ← lone eq.reads
  massert (r.identity = callee)
  let p ← outside r.target
  absent r.guard
  let u ← nth a.selection.system.uses r.reference
  valued u.role
  let c ← given u.callee
  massert (c = callee)
  let d ← given u.demand
  massert (d.reference = r.reference)
  massert (d.callee = callee)
  massert (d.patterns = p)
  let b ← nth a.program.bodies owner
  let o ← nth a.selection.answers key
  let w ← given o
  massert (w.patterns = b.parameters)
  ok (key,r.reference)

private theorem equation_ok {owner callee : graph.Instance} {a : Analysis} {r : signature.Key × graph.Node}
    (h : equation owner callee a = ok r) : ∃ eq p u b,
      a.selection.system.signatures.val[owner.val]? = some (.Known (.Equation r.1)) ∧
      a.selection.system.equations.val[r.1.val]? = some eq ∧ eq.owner = owner ∧
      eq.reads.val = [⟨r.2,callee,.External p,none⟩] ∧
      a.selection.system.uses.val[r.2.val]? = some u ∧ u.role = .Value ∧
      u.callee = some callee ∧ u.demand = some ⟨r.2,callee,p⟩ ∧
      a.program.bodies.val[owner.val]? = some b ∧
      (Lifting.answer a.selection r.1).map (·.patterns) = some b.parameters := by
  simp only [equation,bind_iff,massert_iff,given_iff,nth_iff,lone_iff,absent_iff,ok_iff] at h
  obtain ⟨s,h1,key,h2,eq,h3,_,h4,x,h5,_,h6,p,h7,_,h8,u,h9,_,h10,c,h11,_,rfl,d,h12,_,d1,_,d2,_,d3,b,h13,o,h14,
    w,h15,_,h16,rfl⟩ := h
  rw [known_ok h2] at h1
  obtain ⟨x1,x2,x3,x4⟩ := x
  obtain ⟨y1,y2,y3⟩ := d
  dsimp only at h6 h7 h8 h9 d1 d2 d3 ⊢
  subst h6 h8 d1 d2 d3
  rw [outside_ok h7] at h5
  exact ⟨eq,_,u,b,h1,h3,h4,h5,h9,valued_ok h10,h11,h12,h13,by simp [Lifting.answer,h14,h15,h16]⟩

/-- The rewritten row of `K` calls `Inc` with the lifted parameter. -/
def lift (inc nk nx : Slice U16) (a : Analysis) : Result Unit := do
  admitted a.admission
  let root ← given a.root
  let c ← member a.program root 1#usize inc
  let m ← member a.program root 0#usize nk
  let x ← parameter a.program c.2
  spells a.program x nx
  let z ← parameter a.program m.2
  massert (z = x)
  let r ← equation m.2 c.2 a
  let b ← nth a.program.bodies m.2
  let out ← single a.program b.output
  let t ← term a.program out
  let e ← plus t
  let left ← term a.program e.1
  let k ← called left
  massert (k.1 = r.2)
  let head ← term a.program r.2
  let n ← read head
  spells a.program n inc
  let i ← single a.program k.2
  let arg ← term a.program i
  let q ← input arg
  massert (q = x)

theorem lift_ok {inc nk nx : Slice U16} {a : Analysis} {u : Unit} (h : lift inc nk nx a = ok u)
    (k1 : inc.val = RustM2.Encoding.units "Inc") (k2 : nk.val = RustM2.Encoding.units "K")
    (k3 : nx.val = RustM2.Encoding.units "x") : Required.Lift a := by
  simp only [lift,bind_iff,massert_iff,given_iff,nth_iff] at h
  obtain ⟨_,h1,root,h2,c,h3,m,h4,x,h5,_,h6,z,h7,_,rfl,r,h8,b,h9,out,h10,t,h11,e,h12,left,h13,k,h14,_,h15,head,h16,
    n,h17,_,h18,i,h19,arg,h20,q,h21,rfl⟩ := h
  obtain ⟨eq,p,w,b2,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10⟩ := equation_ok h8
  cases Option.some.inj (h9.symm.trans e9)
  have t1 := term_ok h11
  rw [plus_ok h12] at t1
  have t2 := term_ok h13
  rw [called_ok h14,h15] at t2
  have t3 := term_ok h16
  rw [read_ok h17] at t3
  have t4 := term_ok h20
  rw [input_ok h21] at t4
  exact ⟨admitted_ok h1,root,c.1,m.1,c.2,m.2,q,r.1,eq,r.2,p,w,b,out,e.1,e.2,k.2,i,n,h2,member_ok h3 k1,
    member_ok h4 k2,spelled_ok h6 k3,parameter_ok h5,parameter_ok h7,e1,e2,e3,e4,e5,e6,e7,e8,h9,e10,
    single_ok h10,t1,t2,t3,spelled_ok h18 k1,single_ok h19,t4⟩

/-! ### A padded text -/

def single' (x : evaluation.Value) : Result evaluation.Item :=
  match x with
  | .Single i => ok i
  | _ => fail .panic

def truth (x : evaluation.Item) : Result Unit :=
  match x with
  | .Boolean b => massert (b = true)
  | _ => fail .panic

/-- The value of the padded identity. -/
def answered (x : evaluation.Answer) : Result Unit :=
  match x with
  | .Value v n => do
    massert (n = 1#usize)
    let i ← single' v
    truth i
  | _ => fail .panic

private theorem answered_ok {x : evaluation.Answer} {u : Unit} (h : answered x = ok u) :
    x = .Value (.Single (.Boolean true)) 1#usize := by
  unfold answered at h
  split at h
  · simp only [bind_iff,massert_iff] at h
    obtain ⟨_,rfl,i,h1,h2⟩ := h
    unfold single' at h1
    split at h1
    · cases Result.ok_injective h1
      unfold truth at h2
      split at h2
      · rw [massert_iff] at h2; rw [h2]
      · exact absurd h2 fail_not_ok
    · exact absurd h1 fail_not_ok
  · exact absurd h fail_not_ok

def finished (r : core.result.Result evaluation.Report source.Limit) : Result Unit :=
  match r with
  | .Ok r => answered r.answer
  | .Err _ => fail .panic

theorem finished_ok {r : core.result.Result evaluation.Report source.Limit} {u : Unit}
    (h : finished r = ok u) :
    ∃ x, r = .Ok x ∧ x.answer = .Value (.Single (.Boolean true)) 1#usize := by
  unfold finished at h
  split at h
  · exact ⟨_,rfl,answered_ok h⟩
  · exact absurd h fail_not_ok

def lengthy (e : source.Limit) : Result Unit :=
  match e with
  | .Length => ok ()
  | _ => fail .panic

def refusedLength (r : core.result.Result evaluation.Report source.Limit) : Result Unit :=
  match r with
  | .Err e => lengthy e
  | .Ok _ => fail .panic

theorem refusedLength_ok {r : core.result.Result evaluation.Report source.Limit} {u : Unit}
    (h : refusedLength r = ok u) : r = .Err .Length := by
  unfold refusedLength at h
  split at h
  · unfold lengthy at h
    split at h
    · rfl
    · exact absurd h fail_not_ok
  · exact absurd h fail_not_ok

/-! ### Complete runs -/

def providerRun (lib nx na ny t : Slice U16) : Result Unit := do
  let d ← katlang_kernel.run t
  provider lib nx na ny d.input

def liftRun (inc nk nx t : Slice U16) : Result Unit := do
  let d ← katlang_kernel.run t
  lift inc nk nx d.input

def executed (t : Slice U16) : Result Unit := do
  let d ← katlang_kernel.run t
  admitted d.input.admission
  let r ← given d.execution
  finished r

def stopped (t : Slice U16) : Result Unit := do
  let d ← katlang_kernel.run t
  admitted d.input.admission
  let r ← given d.execution
  refusedLength r

end Look

end RustM4.SourceRuns

copy_runs RustM4.SourceRuns.Look.providerRun RustM4.SourceRuns.Look.liftRun
  RustM4.SourceRuns.Look.executed RustM4.SourceRuns.Look.stopped
