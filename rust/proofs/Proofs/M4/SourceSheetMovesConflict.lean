import Proofs.M4.SourceSheetMovesShared

/-! A spread argument forces a new expression, hence a new argument
bundle. The unvisited enclosure of that bundle has not been published.
The two outputs prevent a global body equation for any row function. -/

namespace RustM4.Sheet.SourceSheetMoves

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution
open Configured.SourceLocating (Origins Steady before associated stamped replaced_entry)
open Configured.SourceScheduledRewriting (Under)
open Host.Storage (TermAddress cells)
open HostRules (nodeUnits linkUnits)

variable {b g h z : graph.Graph} {m u v : overlay.Map} {n j : graph.Node} {r t : graph.Rows}
  {xs ys : List graph.Node} {a c i k : Nat}

open Configured.SourceSettling (Placed)
open SourceImage.Discovery (Job)

variable {o : Opening} {s : Settled o} {q : Detected o} {d : Cast}

def SingleSpread (o : Opening) :=
  ∃ (a : syntax.Application) (e : syntax.Expression),
    o.p.worksheet = .Application a ∧ a.arguments.val = [⟨e,true⟩]

private theorem rebased {e c p} (pass : Tour q) (live : Placed q.u n)
    (get : o.l.program.nodes.val[n.val]? = some e) (form : e.term = .Spread c p) :
    dest q.map n ≠ n := by
  obtain ⟨g,_,_,_,old,_,run,_,_⟩ := pass.seen n live
  have found := old.tables.1 _ _ get
  simp only [overlay.Map.detector,overlay.Map.children,(Admit.expr_iff ..).mpr found,bind_ok,form] at run
  obtain ⟨_,_,run⟩ := returned run
  rw [overlay.Map.from] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  have eq := (Prod.mk.inj (Result.ok_injective run)).1
  rw [←eq]
  intro same
  have low := (List.getElem?_eq_some_iff.mp found).choose
  exact Nat.ne_of_gt low (by simpa using congrArg (·.val) same)

theorem spread_row (shape : SingleSpread o) :
    ∃ (d : Cast) (n : graph.Node), o.c = some d ∧ d.slots = [n] ∧
      ∃ e c p, o.l.program.nodes.val[n.val]? = some e ∧ e.term = .Spread c p := by
  obtain ⟨a,_,form,args⟩ := shape
  obtain ⟨_,_,_,load⟩ := o.entry.acquired
  have scene := load.scene
  rw [form] at scene
  generalize o.c = c at scene ⊢
  cases scene with
  | @call d _ _ _ clause =>
    have items := clause.call.each
    rw [args] at items
    generalize eq : d.slots = xs at items
    cases items with
    | cons h t =>
      cases t
      cases h with
      | spread hit kind _ => exact ⟨_,_,rfl,eq,_,_,_,hit,kind⟩

private theorem fixed_enclosure (hd : o.c = some d) (slots : d.slots = [n])
    (pass : Tour q) {u : Move} (all : Carries o.l.program q.h u) :
    u.row d.args = d.args := by
  obtain ⟨a,_,clause⟩ := invocation hd
  obtain ⟨x,hit,kind,_⟩ := clause.call.row
  have caller : Outlet q.toSettled (.row o.row) d.args :=
    .call (parents q.toSettled).1.first hit kind
  have here : n ∈ d.slots := by simp [slots]
  obtain ⟨id,body,get,out⟩ := scratch_output hd
  have root : id ≠ 0#usize := by
    rintro rfl
    cases Option.some.inj (get.symm.trans (way o).body)
    have one : Outlet q.toSettled (.body 0#usize) d.args := out ▸ Outlet.root
    cases caller.sole one clause.call.args here
  have proc : ∀ b, o.c = some b → id ≠ b.prop.body := by
    intro b hb
    cases Option.some.inj (hb.symm.trans hd)
    rintro rfl
    cases Option.some.inj (get.symm.trans (inner hd).1.read)
    have one : Outlet q.toSettled (.body d.prop.body) d.args := out ▸ Outlet.body hd
    cases caller.sole one clause.call.args here
  obtain ⟨_,read,_,_,moved,_⟩ := all.bodies id _ get
  cases Option.some.inj (read.symm.trans ((pass.other id root proc).trans get))
  rw [←out,←moved]

/-- At every such detector return there is no global move, even with no
requirements on the reference table in the proposed move. -/
theorem no_carries (shape : SingleSpread o) (pass : Tour q) (u : Move) :
    ¬Carries o.l.program q.h u := by
  intro all
  obtain ⟨d,n,hd,slots,e,c,p,get,form⟩ := spread_row shape
  have fixed := fixed_enclosure hd slots pass all
  obtain ⟨_,_,clause⟩ := invocation hd
  obtain ⟨x,at_,call,_⟩ := clause.call.row
  have row := clause.call.args
  rw [slots] at row
  have live := (parents q.toSettled).1
  have use := live.child o.row live.first n (by rw [kids_call at_ call row]; simp)
  have different := rebased pass use get form
  obtain ⟨out,root,ns,old,after,_⟩ := pass.first
  cases same_row old (way o).output
  obtain ⟨_,root',_,_,written,_⟩ := all.bodies _ _ (way o).body
  cases Option.some.inj (root'.symm.trans root)
  have result := all.rows _ _ (way o).output
  rw [←written] at result
  have same := same_row after result
  simp only [List.map_singleton,List.cons.injEq] at same
  obtain ⟨y,hit,moved⟩ := all.nodes _ _ at_
  rw [←same.1] at hit
  obtain ⟨_,_,read,hit',_,_,copy⟩ := pass.copies _ live.first
  cases Option.some.inj (read.symm.trans at_)
  cases Option.some.inj (hit'.symm.trans hit)
  have shape' := moved.shape
  rw [call] at shape' copy
  obtain ⟨t,eq,ys,before,after',_⟩ := copy
  cases same_row before row
  simp only [fixed] at shape'
  have arg := (graph.Term.Call.inj (eq.symm.trans shape')).2
  rw [arg] at after'
  have eq' := same_row after' (kept_row pass.growth.rows row)
  exact different (by simpa using eq')

end RustM4.Sheet.SourceSheetMoves
