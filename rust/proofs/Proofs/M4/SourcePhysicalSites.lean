import Proofs.M4.SourceSpliceReads
import Proofs.M4.SourceVisitFacts

/-! A splice can affect a call sharing the replaced node. The
waiting stack rules this out by physical address, even for a
completion under a chain of imports. Name embeddings allow a
later URL to be read from a table extended since the splice. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported modules.acquire

variable {l k : Loader} {g h : graph.Graph} {n out : reports.Reports}
  {price : Nat} {o : Origin} {units ids : List graph.Unit} {todo tasks : List Step}
  {id : graph.Instance} {x : Step} {w : List U16}

private theorem later_literal {node} {names} (lit : Literal g node w)
    (later : Words.Embeds g.names names) : Literal {g with names} node w := by
  obtain ⟨f,item,args,key,url,s,e,a,b,c,d,ys,call,read,load,row,one,str,text⟩ := lit
  exact ⟨f,item,args,key,url,s,e,a,b,c,d,ys,call,read,later _ _ load,row,one,str,later _ _ text⟩

private theorem later_edit {node holder} (edit : Replacement g h node holder id) :
    h.names = g.names ∧ ∀ names, Replacement {g with names} {h with names} node holder id := by
  cases holder <;> obtain ⟨a,v,read,rfl,write⟩ := edit <;>
    exact ⟨rfl,fun _ => ⟨a,v,read,rfl,write⟩⟩

theorem OnStack.replaced (prior : OnStack g (x :: todo)) (once : PendingNodes g (x :: todo))
    (lit : Literal g (pendingNode x) w)
    (edit : Replacement g h (pendingNode x) (directive x).holder id) : OnStack h todo := by
  intro y mem names extend
  obtain ⟨eq,replace⟩ := later_edit edit
  rw [eq] at extend
  have here := prior _ (List.mem_cons_self ..) names extend
  exact (source_splice_reads here.holder (later_literal lit extend) (replace names)).1
    (directive y) (once.pop.2 y mem) (prior.tail _ mem names extend)

theorem OnStack.after (prior : OnStack g (x :: todo))
    (before : Walking price o l g units (x :: todo))
    (step : Effect o l g n units todo x k h out ids tasks) : OnStack h tasks := by
  cases step with
  | refused => exact prior.tail
  | deferred tag run =>
    obtain ⟨_,_,edits,_⟩ := flag_write (Loading.postponed tag run)
    exact fun y mem => (prior.tail _ mem).flags edits
  | @fresh c y t _ _ _ _ _ _ _ _ _ fetch =>
    exact prior.fetch (r := requestAt l c y t) before.spelling fetch
  | cached sel _ _ _ hit =>
    cases hit with
    | over => exact prior.tail
    | paid _ _ _ edit _ =>
      obtain ⟨key,form,word,_⟩ := sel.written
      have lit := (prior _ (List.mem_cons_self ..)).now.literal key _ form word
      exact prior.replaced before.nodes lit edit
  | closed frame _ edit _ =>
    obtain ⟨_,_,lit,_⟩ := frame.literal
    exact prior.replaced before.nodes lit edit

theorem physical_sites (price : Nat) : Physical price := by
  intro o l g n units tasks path
  induction path with
  | beginAt first => exact OnStack.start first
  | advance _ before _ _ _ _ _ change _ _ ih => exact ih.after (before.work _) change

end RustM4.SourceAdmission.SourceBranches
