import Proofs.M4.SourceLoadRun

/-! A spelling can first become available after an append. Keep the
physical shape of each waiting call for every later table of names.
Changing the pending bit or the module does not change the singleton
output by which a holder is recognized. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported modules.acquire

def OnFile (g : graph.Graph) (x : modules.discover.Load) :=
  ∀ names, Words.Embeds g.names names → SiteReads {g with names} x

def OnStack (g : graph.Graph) (todo : List Step) :=
  ∀ x ∈ todo, OnFile g (directive x)

variable {g h : graph.Graph} {x : modules.discover.Load} {todo : List Step}

theorem OnFile.now (file : OnFile g x) : SiteReads g x :=
  file g.names (.refl _)

theorem OnFile.found {key st xs}
    (load : Words.Spells g.names key (.text (RustM2.Encoding.units "load")))
    (scan : modules.discover.sites g key st = .ok xs) (hit : x ∈ xs.val) : OnFile g x := by
  intro names extend
  refine ⟨source_load_holder scan x hit,?_⟩
  intro url w fixed text
  obtain ⟨f,n,args,s,e,a,b,c,d,ys,call,read,row,one,str⟩ :=
    source_static_call scan x hit url fixed
  exact ⟨f,n,args,key,url,s,e,a,b,c,d,ys,call,read,extend _ _ load,row,one,str,text⟩

theorem OnFile.kept (file : OnFile g x) (keep : SourceImage.Preserved g h) : OnFile h x := by
  obtain ⟨nodes,members,bodies,_,rows,patterns,words,_⟩ := keep
  intro names later
  have before := file names (fun k w stored => later _ _ (words k w stored))
  constructor
  · intro m place
    obtain ⟨p,a,ps,opens,out,mem,body,kind,no,empty,pars,nil,uses,free,read,one⟩ :=
      before.holder m place
    exact ⟨p,a,ps,opens,out,members _ _ mem,bodies _ _ body,kind,no,empty,patterns _ _ pars,nil,
      rows _ _ uses,free,rows _ _ read,one⟩
  intro url w fixed word
  obtain ⟨f,n,args,key,k,s,e,a,b,c,d,ys,call,read,load,row,one,str,text⟩ :=
    before.literal url w fixed word
  exact ⟨f,n,args,key,k,s,e,a,b,c,d,ys,nodes _ _ call,nodes _ _ read,load,rows _ _ row,one,
    nodes _ _ str,text⟩

theorem OnFile.marked {id unit} (file : OnFile g x) (edit : Marked g h id unit) : OnFile h x := by
  obtain ⟨changed,bodies,hit,rfl,write⟩ := edit
  intro names later
  have before := file names later
  refine ⟨?_,before.literal⟩
  intro m place
  obtain ⟨p,a,ps,opens,out,mem,body,kind,no,empty,pars,nil,uses,free,read,one⟩ :=
    before.holder m place
  change g.bodies.val[p.body.val]? = some a at body
  by_cases same : id.val = p.body.val
  · rw [same] at hit
    cases Option.some.inj (hit.symm.trans body)
    have inside := (List.getElem?_eq_some_iff.mp hit).choose
    cases unit with
    | none =>
      refine ⟨p,{changed with pending := true},ps,opens,out,mem,?_,kind,no,empty,pars,nil,uses,
        free,read,one⟩
      simp [write,same,inside]
    | some u =>
      refine ⟨p,{changed with module := some u},ps,opens,out,mem,?_,kind,no,empty,pars,nil,uses,
        free,read,one⟩
      simp [write,same,inside]
  refine ⟨p,a,ps,opens,out,mem,?_,kind,no,empty,pars,nil,uses,free,read,one⟩
  simp [write,same,body]

theorem OnFile.flags {ps} (file : OnFile g x) (edits : Flags g ps h) : OnFile h x := by
  induction edits with
  | none => exact file
  | next edit _ ih => exact ih (file.marked edit)

theorem OnStack.cons {key st xs} (c : Context) (prior : OnStack g todo)
    (load : Words.Spells g.names key (.text (RustM2.Encoding.units "load")))
    (scan : modules.discover.sites g key st = .ok xs) :
    OnStack g (Loading.visits c xs.val ++ todo) := by
  intro task mem
  rcases List.mem_append.mp mem with new | old
  · obtain ⟨item,hit,rfl⟩ := List.mem_map.mp new
    exact OnFile.found load scan hit
  exact prior task old

end RustM4.SourceAdmission.SourceBranches
