import Proofs.M4.SourceAliasRows

/-! A runtime alias whose dotted output changes in both passes.
Reading the first place's rewrite would give the detected node.
The alias contains the second rewrite instead. -/

set_option backward.match.sparseCases false

namespace RustM4.SourceRuns.Alias

open Aeneas.Std Result katlang_kernel Look

def moved (a : Analysis) : Result Unit := do
  massert (a.rewrites.complete = true)
  empty a.facts.recovered.entries
  let e ← nth a.selection.system.equations 1#usize
  massert (e.owner = 2#usize)
  let b ← nth a.program.bodies 2#usize
  absent b.assignment
  let t ← target b.kind
  massert (t = 8#usize)
  let _ ← nth a.program.nodes 8#usize
  let out ← nth a.program.rows b.output
  empty out
  let l ← nth a.scopes.levels 2#usize
  let r ← lone l.written
  massert (r.value = 2#usize)
  massert (r.container = 2#usize)
  let i ← output r.position
  massert (i = 0#usize)
  let _ ← nth a.program.nodes 2#usize
  let p ← nth a.map.places 2#usize
  massert (p.detected = 7#usize)
  massert (p.rewritten = 7#usize)
  let _ ← nth a.program.nodes 7#usize
  let q ← nth a.map.places 7#usize
  massert (q.rewritten = 8#usize)
  let u ← nth a.selection.system.uses 7#usize
  callable u.role

def Moved (a : Analysis) : Prop :=
  a.rewrites.complete = true ∧ a.facts.recovered.entries.val = [] ∧
  ∃ e b ref runtime l p q u,
    a.selection.system.equations.val[1]? = some e ∧ e.owner = 2#usize ∧
    a.program.bodies.val[2]? = some b ∧ b.assignment = none ∧
    b.kind = .Alias 8#usize ref runtime ∧
    Ownership.containsRows a.program b.output [] ∧
    a.scopes.levels.val[2]? = some l ∧
    l.written.val = [⟨2#usize,2#usize,.Output 0#usize⟩] ∧
    8 < a.program.nodes.val.length ∧
    a.map.places.val[2]? = some p ∧ p.detected = 7#usize ∧
    a.map.places.val[p.detected.val]? = some q ∧
    q.rewritten = 8#usize ∧ p.rewritten ≠ q.rewritten ∧
    a.selection.system.uses.val[p.detected.val]? = some u ∧ u.role = .Callable

theorem moved_ok {a v} (h : moved a = ok v) : Moved a := by
  simp only [moved,bind_iff,empty_iff,nth_iff,absent_iff,lone_iff,massert_iff] at h
  obtain ⟨_,complete,_,clean,e,eqn,_,owner,b,body,_,ordinary,t,kind,_,endAt,_,valid,out,
    rows,_,empty,l,level,⟨n,c,pos⟩,one,_,raw,_,holder,i,position,_,first,_,_,p,source,
    _,detected,_,stageOne,_,_,q,lookup,_,rewritten,u,record,role⟩ := h
  have k : ∃ ref runtime, b.kind = .Alias t ref runtime := by
    unfold target at kind
    split at kind
    · cases Result.ok_injective kind; exact ⟨_,_,by assumption⟩
    · exact absurd kind fail_not_ok
  have atPos : pos = .Output i := by
    unfold output at position
    split at position
    · cases Result.ok_injective position; assumption
    · exact absurd position fail_not_ok
  have call : u.role = .Callable := by
    unfold callable at role
    split at role
    · assumption
    · exact absurd role fail_not_ok
  obtain ⟨ref,runtime,kind⟩ := k
  change n = 2#usize at raw
  change c = 2#usize at holder
  rw [raw,holder,atPos,first] at one
  rw [endAt] at kind
  refine ⟨complete,clean,e,b,ref,runtime,l,p,q,u,eqn,owner,body,ordinary,kind,⟨out,rows,empty⟩,
    level,one,(List.getElem?_eq_some_iff.mp valid).1,source,detected,?_,rewritten,?_,?_,call⟩
  · rw [detected]; exact lookup
  · rw [stageOne,rewritten]; simp
  · rw [detected]; exact record

end RustM4.SourceRuns.Alias

copy_runs RustM4.SourceRuns.Alias.moved

namespace RustM4.SourceRuns.Alias

open Aeneas.Std katlang_kernel

def input := [70,40,98,41,61,123,65,61,98,46,120,10,32,65,125,10,48]

noncomputable def exercise (text : Vect Nat) : Option Unit := do
  let d ← KernelRuns.parser.parse text 1000 .Native
  let l ← KernelRuns.acquire text d .Native Vect.empty policy' none
  let (a, _, root) ← KernelRuns.begin l
  let b ← KernelRuns.resolve a root
  KernelRuns.Alias.moved b

theorem run_moved : exercise (Vect.of input) = some () := by by_running

theorem source_alias_moved :
    ∃ t, ∃ ops : Slice prelude.Operation, ∃ d l first original root staged,
      t.val = RustM2.Encoding.units "F(b)={A=b.x\n A}\n0" ∧ ops.val = [] ∧
      parser.parse t 1000#usize .Native = .ok d ∧
      acquire t d .Native ops ⟨1073741824#usize,none⟩ none = .ok l ∧
      katlang_kernel.begin l = .ok (first,original,root) ∧
      resolve first root = .ok staged ∧ Moved staged := by
  have h := run_moved
  simp [exercise,Option.bind_eq_some_iff] at h
  obtain ⟨d',parse,l',acquired,x',old',root',entry,b',next,inspect⟩ := h
  obtain ⟨t,text,units⟩ := submitted (s := "F(b)={A=b.x\n A}\n0") (l := input) (by rfl) (by decide)
  obtain ⟨ops,empty,opsRel⟩ := operations
  obtain ⟨d,read,doc⟩ := KernelRuns.parser.parse.same _ _ units _ 1000#usize rfl _ _ .Native _ parse
  obtain ⟨l,load,loaded⟩ := KernelRuns.acquire.same _ _ units _ _ doc _ _ .Native _ _ opsRel
    _ _ policy_same _ _ .none _ acquired
  obtain ⟨_,start,firstRel⟩ := KernelRuns.begin.same _ _ loaded _ entry
  cases firstRel with
  | mk _ first same _ _ rest =>
    cases rest with
    | mk _ old _ _ root address =>
      obtain ⟨b,step,rel⟩ := KernelRuns.resolve.same _ _ same _ _ address _ next
      obtain ⟨_,checked,_⟩ := KernelRuns.Alias.moved.same _ _ rel _ inspect
      exact ⟨t,ops,d,l,_,_,_,_,text,empty,read,load,start,step,moved_ok checked⟩

end RustM4.SourceRuns.Alias
