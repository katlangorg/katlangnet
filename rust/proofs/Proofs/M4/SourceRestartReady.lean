import Proofs.M4.SourceRestartTable
import Proofs.M4.Edits

/-! Restore the pending clause's module table, then open its copy
for discovery. The loader reads the unchanged caller resources.
The earlier registry supplies the identities of completed sources,
including the root and a splice for each cached response. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage modules.acquire modules.source

variable {l k old : Loader} {state : Modules} {g : graph.Graph} {names : graph.Names}
  {inputs : Inputs} {settings : Settings}

def Occupied (l : Loader) (state : Modules) (k : Loader) :=
  ∀ u s t, Recorded state u s → s.completed = true →
    Ownership.Entry l.targets s.url 0#usize t → t.index.val < l.cached.val.length →
      ∃ v, k.cached.val[t.index.val]? = some (some v)

def Backed (l : Loader) (state : Modules) (k : Loader) :=
  ∀ i u, k.cached.val[i]? = some (some u) →
    ∃ s t, Recorded state u s ∧ s.completed = true ∧
      Ownership.Entry l.targets s.url 0#usize t ∧ t.index.val = i

theorem Restart.ready (history : Restart inputs.resources.val old state l)
    (start : Loader.new g settings inputs = .ok (l,{g with names}))
    (built : Resources.Built g settings inputs l names)
    (keys : k.targets = l.targets) (src : k.state.sources = state.sources)
    (log : k.state.splices = state.splices)
    (hits : Backed l state k) (placed : Occupied l state k) : Registry inputs k := by
  have aligned := built.targets.table
  refine ⟨by rw [keys]; exact source_target_canonical start,?_,?_⟩
  · intro j u read
    obtain ⟨s,t,record,done,key,eq⟩ := hits j u read
    obtain ⟨id,root,valid,event⟩ := history.canonical aligned record done key
    exact ⟨s,t,id,by simpa only [Recorded,src] using record,done,root,
      ⟨by rwa [keys],valid.url,valid.reply⟩,eq,by rwa [log]⟩
  intro u s record done
  have before : Recorded state u s := by simpa only [Recorded,src] using record
  obtain ⟨t,key,low⟩ := history.present aligned before done
  obtain ⟨v,read⟩ := placed _ _ _ before done key (by simpa only [built.cached,
    List.length_replicate] using low)
  obtain ⟨x,p,other,ready,second,same⟩ := hits _ _ read
  have eq := history.unique aligned other ready second before done key same
  exact ⟨t,by rwa [keys],by rwa [←eq]⟩

/-- The selected body, previously pending, must be opened before
collecting the next set of module requests. -/
def opened (g : graph.Graph) (item : PendingBody) (a : graph.Algorithm) :=
  Lowering.put g item.body {a with pending := false}

theorem require_tail {item : PendingBody} {a : graph.Algorithm}
    {out picked : Loader} {h : graph.Graph} {r n : reports.Reports}
    (start : Loader.new g settings inputs = .ok (l,{g with names}))
    (restore : Loader.restore l state item.owner = .ok k)
    (body : g.bodies.val[item.body.val]? = some a)
    (discover : Loader.discover k (opened {g with names} item a)
      ⟨item.body,true,item.level⟩ ⟨item.owner,item.depth,item.base⟩ = .ok picked)
    (run : Loader.execute picked (opened {g with names} item a) r inputs = .ok (out,h,n)) :
    modules.acquire.require g settings inputs state item r = .ok (out.state,h,n) := by
  have edit := Lowering.edit (g := {g with names}) (i := item.body) (a := a) body
  simp only [opened] at discover run
  simp only [modules.acquire.require,start,bind_ok,uncurry_apply_pair,restore,edit,discover,run]

end RustM4.SourceAdmission.SourceBranches
