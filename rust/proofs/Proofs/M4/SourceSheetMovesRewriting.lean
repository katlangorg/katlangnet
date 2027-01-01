import Proofs.M4.SourceSheetMovesLayout

/-! No execution conclusions are fields of the rewrite input.
The schedule, table and retained-address conditions refer only to
the state before rewrite.apply. -/

namespace RustM4.Sheet.SourceSheetMoves.Pages

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution
open Configured.SourceLocating (Origins Steady before associated stamped replaced_entry)
open Configured.SourceScheduledRewriting (Under)
open Host.Storage (TermAddress cells)
open HostRules (nodeUnits linkUnits)

variable {b g h z : graph.Graph} {m u v : overlay.Map} {n j : graph.Node} {r t : graph.Rows}
  {xs ys : List graph.Node} {a c i k : Nat}

open signature (Selection)
open rewrite (Rewrites)

variable {s : scope.Scopes} {sel : Selection} {w w' : Rewrites} {id : graph.Instance}
  {meter clock : budget.Meter} {l : scope.Level} {x : graph.Algorithm}
variable {f : «structure».Facts} {vs : alloc.vec.Vec graph.Node} {p : graph.Patterns}
  {ids : List graph.Instance}

noncomputable def transport (b h : graph.Graph) (sel : Selection) (u : overlay.Map) : Move :=
  ⟨node sel u,row b h sel u⟩

private theorem current {e} (plan : Schedule b s sel f) (pass : Executed b m sel h u)
    (layout : Layout b sel) (get : b.nodes.val[n.val]? = some e) (live : Live sel n) :
    ∃ y, h.nodes.val[(node sel u n).val]? = some y ∧
      Moved (node sel u) (row b h sel u) e y := by
  obtain ⟨_,y,at_,hit,site,extent,shape⟩ := copy plan pass live
  cases Option.some.inj (at_.symm.trans get)
  refine ⟨y,hit,site,extent,?_⟩
  generalize eq : e.term = term at shape ⊢
  cases term <;> dsimp only <;> try trivial
  obtain ⟨t,form,moved⟩ := shape
  rw [row_live pass layout (.call live get eq) (t := t) (by simp [port,hit,form]) moved]
  exact form

theorem carries (plan : Schedule b s sel f) (pass : Executed b m sel h u)
    (layout : Layout b sel) : Carries b h (transport b h sel u) := by
  refine ⟨?_,fun _ _ old => rows plan pass layout old,?_⟩
  · intro j a get
    obtain ⟨op,out⟩ := layout.bodies _ _ get
    by_cases hit : j ∈ sel.system.order.val
    · obtain ⟨y,atY,⟨kind,opens,params,vac⟩,moved⟩ := record plan pass hit get
      have published := row_live pass layout (.body hit get) (t := y.output)
        (by simp [port,atY]) moved
      exact ⟨y,atY,kind,opens.trans (row_fixed _ _ op).symm,published.symm,params,vac⟩
    refine ⟨a,(pass.other _ hit).trans get,rfl,(row_fixed _ _ op).symm,
      (row_fixed _ _ (out hit)).symm,fun _ => rfl,?_⟩
    rintro _ ⟨ps,read,nil⟩
    exact ⟨ps,before pass.growth.kept.patterns read,nil⟩
  intro i e get
  by_cases live : Live sel i
  · exact current plan pass layout get live
  obtain ⟨call,spread⟩ := layout.nodes _ _ get live
  have fixed : node sel u i = i := by simp [node,live]
  unfold transport
  dsimp only
  rw [fixed]
  refine ⟨e,pass.growth.under.read get,rfl,rfl,?_⟩
  generalize eq : e.term = term
  cases term <;> dsimp only
  · obtain ⟨callee,args⟩ := call _ _ eq
    rw [node_still pass callee,row_fixed _ _ args]
  rw [node_still pass (spread _ _ eq)]

structure Input {o : Opening} (q : Edited o) : Prop where
  stored : Stored q.k q.k q.map
  order : Schedule q.k q.u q.sel q.f
  old : Layout q.k q.sel

end RustM4.Sheet.SourceSheetMoves.Pages

namespace RustM4.Sheet.SourceSheetMoves

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution
open Configured.SourceSettling (Placed)

variable {o : Opening}

open Pages

theorem rewriting_of {q : Edited o} (done : q.ed.complete = true) (input : Pages.Input q) :
    Extra q.k q.z ∧ ∃ v, Carries q.k q.z v ∧ Names q v := by
  obtain ⟨pass,_⟩ := series input.order input.stored q.applyStep done
  have short := input.order.size
  refine ⟨pass.growth.extra (by omega) (by omega),transport q.k q.z q.sel q.overlay,
    carries input.order pass input.old,rewrite_names q _ ?_⟩
  intro i e k get spell
  refine node_still pass fun _ => ⟨e,get,?_⟩
  rcases spell with read|param
  · exact .inl (by rw [read]; exact .read _)
  exact .inr ⟨_,param⟩

def RewriteInputs : Prop :=
  ∀ {o : Opening} (q : Edited o), q.ed.complete = true → Answers q.toSettled →
    Configured.SourceFinalPlans.Lifted q.sel q.k q.u → Pages.Input q

theorem rewriting (inputs : RewriteInputs) : Rewriting :=
  fun q done answers plans => rewriting_of done (inputs q done answers plans)

end RustM4.Sheet.SourceSheetMoves
