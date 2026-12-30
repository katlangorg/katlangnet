import Proofs.M4.SourceLoadHolder
import Proofs.M4.SourceLoadLiteral
import Proofs.M4.SourceLoadKeys

/-! The two physical reads used to service a site come from the same
discovery. A resource hit identifies its canonical source by the cache
slot. The requested spelling need not be that source's own URL. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported modules.acquire

structure SiteReads (g : graph.Graph) (x : modules.discover.Load) : Prop where
  holder : ∀ m, x.holder = some m → Holds g x.node m
  literal : ∀ key w, x.form = .Static key → Words.Spells g.names key (.text w) →
    Literal g x.node w

variable {g : graph.Graph} {x : modules.discover.Load} {l : Loader}
    {inputs : modules.source.Inputs} {t : Target} {item : SourceImage.Resource}
    {word : List U16}

theorem SiteReads.scan {key start xs}
    (load : Words.Spells g.names key (.text (RustM2.Encoding.units "load")))
    (scan : modules.discover.sites g key start = .ok xs) (hit : x ∈ xs.val) : SiteReads g x := by
  refine ⟨source_load_holder scan x hit,?_⟩
  intro url w fixed text
  obtain ⟨f,n,args,s,e,a,b,c,d,ys,call,read,row,one,str⟩ :=
    source_static_call scan x hit url fixed
  exact ⟨f,n,args,key,url,s,e,a,b,c,d,ys,call,read,load,row,one,str,text⟩

theorem SiteReads.origin {r : Request} (site : SiteReads g r.literal) : heldAt g r := by
  intro m sel
  obtain ⟨_,_,_,_,_,read,_⟩ := site.holder m sel
  exact (List.getElem?_eq_some_iff.mp read).choose

theorem SiteReads.cached {u : graph.Unit}
    (site : SiteReads g x) (registry : Registry inputs l)
    (table : Resources.Complete g.names l.targets inputs.resources.val)
    (sel : Selected l g inputs x t word item)
    (hit : l.cached.val[t.index.val]? = some (some u)) :
    ∃ src id, Recorded l.state u src ∧ src.completed = true ∧ src.root = some id ∧
      FromLiteral inputs.resources.val g x.node src ∧ ∃ e ∈ l.state.splices.val, e.unit = u := by
  obtain ⟨key,form,spell,_⟩ := sel.written
  exact registry.files.use table (site.literal key word form spell) sel.chosen hit

end RustM4.SourceAdmission.SourceBranches
