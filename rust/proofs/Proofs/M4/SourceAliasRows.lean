import Proofs.M4.SourceAliasNamed

/-! Inspect both equations. The alias check follows the actual output
row, the detected node and its rewrite before comparing with the
published target. The root still uses its physical output. -/

set_option backward.match.sparseCases false

namespace RustM4.SourceRuns.Alias

open Aeneas.Std Result katlang_kernel Configured.AliasSurvey Look

def inferred (k : graph.Definition) : Result Unit :=
  match k with
  | .Inferred => ok ()
  | _ => fail .panic

def target (k : graph.Definition) : Result graph.Node :=
  match k with
  | .Alias t _ _ => ok t
  | _ => fail .panic

def atMember (site : Option scope.Ingress) : Result graph.Member :=
  match site with
  | some (.Member m) => ok m
  | _ => fail .panic

def output (pos : walk.Position) : Result Usize :=
  match pos with
  | .Output i => ok i
  | _ => fail .panic

def rootRow (a : Analysis) (eq : signature.Equation) : Result Unit := do
  empty eq.reads
  let b ← nth a.program.bodies eq.owner
  inferred b.kind
  let out ← nth a.program.rows b.output
  empty out
  let l ← nth a.scopes.levels eq.owner
  empty l.written
  let recorded ← nth a.selection.system.rows eq.owner
  empty recorded

theorem root_ok {a eq v} (h : rootRow a eq = ok v) : Root a eq := by
  simp only [rootRow,bind_iff,empty_iff,nth_iff] at h
  obtain ⟨_,reads,b,body,_,kind,out,rows,_,physical,l,level,_,written,record,get,nil⟩ := h
  refine ⟨reads,b,l,record,body,?_,⟨out,rows,physical⟩,level,written,get,nil⟩
  unfold inferred at kind
  split at kind
  · assumption
  · exact absurd kind fail_not_ok

def transport (a : Analysis) (eq : signature.Equation) : Result Unit := do
  empty eq.reads
  let b ← nth a.program.bodies eq.owner
  let t ← target b.kind
  absent b.assignment
  let out ← nth a.program.rows b.output
  empty out
  let l ← nth a.scopes.levels eq.owner
  let _ ← atMember l.ingress
  let row ← lone l.written
  massert (row.container = eq.owner)
  let index ← output row.position
  massert (index = 0#usize)
  let _ ← nth a.program.nodes row.value
  let _ ← nth a.program.nodes t
  let p ← nth a.map.places row.value
  let q ← nth a.map.places p.detected
  massert (q.rewritten = t)
  let recorded ← nth a.selection.system.rows eq.owner
  let n ← lone recorded
  massert (n = p.detected)
  named a p.detected

theorem transport_ok {a eq v} (h : transport a eq = ok v) : Transport a eq := by
  simp only [transport,bind_iff,empty_iff,nth_iff,absent_iff,lone_iff,massert_iff] at h
  obtain ⟨_,reads,b,body,t,kind,_,ass,out,rows,_,physical,l,level,mem,ingress,
    ⟨raw,container,pos⟩,one,_,owner,index,idx,_,atZero,_,bound,_,valid,p,source,q,detected,
    _,result,record,get,n,singleton,_,atRead,checked⟩ := h
  have k : ∃ ref runtime, b.kind = .Alias t ref runtime := by
    unfold target at kind
    split at kind
    · cases Result.ok_injective kind; exact ⟨_,_,by assumption⟩
    · exact absurd kind fail_not_ok
  have site : l.ingress = some (.Member mem) := by
    unfold atMember at ingress
    split at ingress
    · cases Result.ok_injective ingress; assumption
    · exact absurd ingress fail_not_ok
  have atPos : pos = .Output index := by
    unfold output at idx
    split at idx
    · cases Result.ok_injective idx; assumption
    · exact absurd idx fail_not_ok
  obtain ⟨ref,runtime,kind⟩ := k
  change container = eq.owner at owner
  rw [owner,atPos,atZero] at one
  rw [atRead] at singleton
  exact ⟨reads,b,l,record,t,ref,runtime,raw,p,q,mem,body,kind,ass,⟨out,rows,physical⟩,
    level,site,one,(List.getElem?_eq_some_iff.mp bound).1,(List.getElem?_eq_some_iff.mp valid).1,
    source,detected,result,get,singleton,named_ok checked⟩

def survey (a : Analysis) : Result Unit := do
  massert (a.rewrites.complete = true)
  let eqs ← pair a.selection.system.equations
  rootRow a eqs.1
  transport a eqs.2

theorem survey_ok {a v} (h : survey a = ok v) :
    a.rewrites.complete = true ∧
    ∃ root other, a.selection.system.equations.val = [root,other] ∧
      Root a root ∧ Transport a other ∧
      ∀ m, Completion.Survey a.selection a.program (refs a) m := by
  simp only [survey,bind_iff,massert_iff,pair_iff] at h
  obtain ⟨_,done,eqs,both,_,first,second⟩ := h
  exact ⟨done,_,_,both,root_ok first,transport_ok second,
    source_alias_survey both (root_ok first) (transport_ok second)⟩

end RustM4.SourceRuns.Alias

copy_runs RustM4.SourceRuns.Alias.survey
