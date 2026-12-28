import Proofs.M4.ShortRun
import Proofs.M4.PlainBound
import Proofs.M4.PlainTour
import Relations.M4.DataRoot

/-! The declaration pass supplies the order. The shape and sharing of
the graph determine the entire charge sequence, independently of any
result returned by validation. -/

namespace RustM4.HostRules

open Aeneas.Std katlang_kernel RustM2 Structural ParentGraph
open Admit.Walk (Table Surveyed)

variable {g : graph.Graph} {d : Network} {root : Part} {s : admission.order.Order}

theorem DataRoot.no_bodies (vacant : g.bodies.val = []) (plain : simple root) :
    DataRoot g root := by
  intro d table here p reached
  suffices p ∈ d.nodes ∧ simple p from this.2
  induction reached with
  | here => exact ⟨here,plain⟩
  | next _ step ih =>
    obtain ⟨a,edge,rfl⟩ := List.mem_map.mp step
    exact ⟨table.closed _ ih.1 _ edge,nextSimple table vacant ih.2 ih.1 edge⟩

theorem plain_charges (table : Table g d) (here : root ∈ d.nodes) (sv : Surveyed g d root s)
    (data : DataRoot g root) :
    ∃ m, InitialMeter g m ∧ ∀ bs, Charges d root [] [.enter root] bs →
      admission.validation.check g s root = .ok (forecast m bs) := by
  obtain ⟨policy,m,standard,init,startClock⟩ := Cost.standard g
  have parts (p) (mem : p ∈ s.after.val) := data _ table here p ((sv.reached p).mp mem)
  obtain ⟨r,regions,empty⟩ := Regions.vacant table parts (surveyed_nodes table here sv) m
  obtain ⟨c,make',memo,unseen⟩ := Memo.fresh m
  obtain ⟨ch,make,_⟩ := blank
  obtain ⟨h,new,_⟩ := Kept.fresh g
  obtain ⟨a,start,base⟩ := Stack.fresh Job
  obtain ⟨b,push,tasks⟩ := Stack.push base (.Enter ⟨root,0#usize,none,0#usize⟩ : Job)
    (by have := RustM2.room; simp; omega)
  let v : Validation := ⟨c,r,ch,h,m,none,b⟩
  refine ⟨m,startClock,?_⟩
  intro bs trace
  have ready : Short.Ready d root [] v :=
    ⟨empty,memo,rfl,startClock.scope,fun p => by simp [v,unseen]⟩
  have width : Short.Width d [] [.enter root] :=
    ⟨by simp,by simp,by simpa [Short.handle] using here,by simp [Short.frames]⟩
  obtain ⟨result,run,ok⟩ := Short.run table sv trace v ready tasks width
  rcases result with ⟨t,out⟩
  simp only [admission.validation.check,standard,init,make',regions,make,new,start,push,bind_ok,
    uncurry_apply_pair]
  unfold v at run
  rw [run,bind_ok,← ok]
  cases flag : t.failure <;> cases out <;> simp [answer,flag]

theorem plain_verdict (table : Table g d) (here : root ∈ d.nodes) (sv : Surveyed g d root s)
    (data : DataRoot g root) :
    ∃ v, admission.validation.check g s root = .ok v ∧ PlainResult g root v ∧
      (ShortWalk g root → v = .Admitted) := by
  obtain ⟨_,_,seq,_⟩ := Admit.Walk.survey table here
  obtain ⟨ps,walk,_,_⟩ := seq.visit
  have parts (p) (mem : p ∈ ps) := data _ table here p ((walk.exact p).mp mem)
  obtain ⟨bs,plan,_⟩ := Plain.initial table parts here (data _ table here _ .here) walk
  obtain ⟨m,initial,run⟩ := plain_charges table here sv data
  exact ⟨_,run bs plan,⟨d,m,bs,table,here,initial,plan,rfl⟩,
    fun small => small.fits table here initial plan⟩

theorem plain_entry {e : host.Entry} (table : Table g d) (here : Admit.start e ∈ d.nodes)
    (vacant : g.bodies.val = []) : simple (Admit.start e) := by
  cases e with
  | Expression => trivial
  | Algorithm i =>
    have kids := table.read (.Body i) here
    generalize d.children (.Body i) = arcs at kids
    cases kids with
    | body get => simp [vacant] at get

theorem DataRoot.empty {e : host.Entry} (vacant : g.bodies.val = []) :
    DataRoot g (Admit.start e) := by
  intro d table here
  exact DataRoot.no_bodies vacant (plain_entry table here vacant) d table here

theorem plain_space (table : Table g d) (here : root ∈ d.nodes) (sv : Surveyed g d root s)
    (small : ShortWalk g root) : admission.validation.check g s root = .ok .Admitted := by
  have kind : simple root := by
    obtain ⟨_,count,_⟩ := small.cost
    cases count with
    | node _ plain => exact plain
  obtain ⟨_,run,_,yes⟩ := plain_verdict table here sv (.no_bodies small.plain kind)
  rwa [yes small] at run

theorem InitialMeter.same_forecast {m w : Meter} (a : InitialMeter g m)
    (b : InitialMeter g w) (bs : List Bool) : forecast m bs = forecast w bs := by
  have work := UScalar.eq_of_val_eq (a.work.trans b.work.symm)
  have storage := UScalar.eq_of_val_eq (a.storage.trans b.storage.symm)
  simp only [forecast,work,storage,a.empty.1,a.empty.2,b.empty.1,b.empty.2,a.source,b.source]

/-- At the final validation stage the bill is exact in both directions
whenever the root reaches only expressions and bundles. The left side makes no choice of
declaration order, traversal implementation or meter operations. -/
theorem plain_iff (table : Table g d) (here : root ∈ d.nodes) (data : DataRoot g root)
    (v : admission.Verdict) :
    PlainResult g root v ↔ ∃ order, admission.order.declarations g root = .ok order ∧
      admission.validation.check g order root = .ok v := by
  constructor
  · rintro ⟨network,m,bs,description,start,init,trace,rfl⟩
    obtain ⟨order,declared,_,survey⟩ := Admit.Walk.survey description start
    obtain ⟨w,standard,run⟩ := plain_charges description start survey data
    exact ⟨order,declared,by rw [init.same_forecast standard]; exact run bs trace⟩
  rintro ⟨order,declared,run⟩
  obtain ⟨other,visit,_,survey⟩ := Admit.Walk.survey table here
  cases Result.ok_injective (visit.symm.trans declared)
  obtain ⟨_,actual,result,_⟩ := plain_verdict table here survey data
  rwa [Result.ok_injective (run.symm.trans actual)]

end RustM4.HostRules
