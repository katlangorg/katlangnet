import Proofs.M4.SourceSheetMovesReceipt

/-! Transfer the five checks on the example from the copied records
to the extraction. In particular every read, including a retained one,
is covered by the check on all expression slots. -/

namespace RustM4.Sheet.SourceSheetMoves.Example

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution
open RustM4.SourceRuns

private def flag (e : graph.Expression) : Bool :=
  match e.term with
  | .Read _ => true
  | _ => false

private theorem read_eq {v e} (h : KernelRuns.graph.Expression.same v e) : read v = flag e := by
  induction h using KernelRuns.graph.Expression.same.rec with
  | mk _ _ term => induction term using KernelRuns.graph.Term.same.rec <;> rfl

private theorem each {v es} (h : Items KernelRuns.graph.Expression.same v es) :
    v.map read = es.map flag := by
  induction h with
  | nil => rfl
  | cons _ _ edge _ _ _ ih => simp only [List.map_cons,read_eq edge,ih]

private theorem table {u g} (h : KernelRuns.graph.Graph.same u g) :
    entries u = g.nodes.val.map flag := by
  induction h using KernelRuns.graph.Graph.same.rec with
  | mk _ _ _ _ _ _ _ _ _ _ _ nodes => exact each (SourceRuns.Lists.items nodes)

private theorem property {v b} (h : KernelRuns.graph.Algorithm.same v b) :
    Opt Num (KernelRuns.graph.Algorithm.rec (motive := fun _ => Option Nat)
      (fun _ _ _ _ _ _ _ _ _ ps _ _ _ => ps.get 0) v) b.properties.val[0]? := by
  induction h using KernelRuns.graph.Algorithm.same.rec with
  | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ props =>
    exact SourceRuns.Lists.get props _

private theorem first {u g} (h : KernelRuns.graph.Graph.same u g) (zero : member u = some 0)
    {x} (get : g.bodies.val[(0#usize : Usize).val]? = some x) :
    x.properties.val[0]? = some 0#usize := by
  obtain ⟨b,body,ok⟩ := Option.bind_eq_some_iff.mp zero
  obtain ⟨a,step,link⟩ := KernelRuns.graph.Graph.body.same _ _ h 0 0#usize rfl b body
  cases Option.some.inj (((Admit.body_iff ..).mp step).symm.trans get)
  have read := property link
  rw [ok] at read
  generalize x.properties.val[0]? = o at read ⊢
  cases read with
  | some _ _ num => exact congrArg some (UScalar.eq_of_val_eq num)

private theorem points {u f} (h : KernelRuns.«structure».Facts.same u f)
    (zero : direct u = some 0) : Points f 1#usize (.Direct 0#usize) := by
  obtain ⟨v,ref,ok⟩ := Option.bind_eq_some_iff.mp zero
  obtain ⟨a,step,link⟩ := KernelRuns.«structure».Facts.reference.same _ _ h 1 1#usize rfl v ref
  refine ⟨a,?_,?_⟩
  · simp only [«structure».Facts.reference,fetch,deref_val,bind_ok] at step
    cases get : f.references.val[(1#usize : Usize).val]? <;> rw [get] at step
    · simp at step
    exact congrArg some (Result.ok_injective step)
  induction link using KernelRuns.«structure».Reference.same.rec with
  | mk _ _ res =>
    induction res using KernelRuns.«structure».Resolution.same.rec <;> cases ok
    rename_i num
    exact congrArg «structure».Resolution.Direct (UScalar.eq_of_val_eq num)

private theorem settled {u f} (h : KernelRuns.«structure».Facts.same u f)
    (ok : ready u = true) : f.settled = true := by
  induction h using KernelRuns.«structure».Facts.same.rec with
  | mk _ _ _ _ _ _ _ _ _ _ _ eq => simp_all [ready]

private theorem space {o : Opening} {a b m t} (start : KernelRuns.budget.Meter.same a m)
    (last : KernelRuns.budget.Meter.same b t) (ok : budget a b = true)
    (clock : m = o.m) : Share o t 2 := by
  obtain ⟨work,_,lookup⟩ := SourceSheetExposure.charges o.entry
  unfold Share
  rw [←clock]
  induction start using KernelRuns.budget.Meter.same.rec
  induction last using KernelRuns.budget.Meter.same.rec with
  | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fail _ _ cancel =>
    cases fail <;> cases cancel <;> simp [budget,enough] at ok
    simp only [Num] at *
    refine ⟨⟨rfl,?_,?_,rfl⟩,?_,?_⟩ <;> simp only <;> omega

structure Tested (a : Analysis) (f : «structure».Facts) (t : budget.Meter) : Prop where
  ready : f.settled = true
  first : ∀ x, a.program.bodies.val[(0#usize : Usize).val]? = some x →
    x.properties.val[0]? = some 0#usize
  reads : ∀ n k, Reads a.program n k → n = 1#usize
  direct : Points f 1#usize (.Direct 0#usize)
  room : ∀ o : Opening, a.meter = o.m → Share o t 2

private theorem only_read {u g} (h : KernelRuns.graph.Graph.same u g)
    (list : entries u = [false,true,false,false,false]) :
    ∀ n k, Reads g n k → n = 1#usize := by
  rintro n k ⟨e,get,term⟩
  have found : (g.nodes.val.map flag)[n.val]? = some true := by
    simp [get,flag,term]
  rw [←table h,list] at found
  have low := (List.getElem?_eq_some_iff.mp found).choose
  simp at low
  apply UScalar.eq_of_val_eq
  generalize n.val = i at found low ⊢
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl <;> first | rfl | cases found

theorem transfer {v a} (pair : KernelRuns.Analysis.same v a)
    (ok : inspect v = some ([false,true,false,false,false],some 0,some 0,true,true)) :
    ∃ s f l m, «structure».settle a.program a.scopes a.facts a.deferred.layers a.meter = .ok (s,f,l,m) ∧
      Tested a f m := by
  induction pair using KernelRuns.Analysis.same.rec with
  | mk _ _ deferred _ _ _ _ _ _ _ _ _ _ _ graph _ _ _ _ _ _ _ _ _ _ _ scopes _ _ facts _ _ meter =>
    induction deferred using KernelRuns.materialization.Deferred.same.rec with
    | mk _ _ _ _ _ _ _ _ _ _ _ layers =>
      simp only [inspect] at ok
      obtain ⟨⟨_,_,_,_⟩,run,result⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨⟨_,_,_,_⟩,call,same⟩ := KernelRuns.«structure».settle.same _ _ graph _ _ scopes _ _
        facts _ _ layers _ _ meter _ run
      cases same with
      | mk _ _ _ _ _ next =>
        cases next with
        | mk _ _ kept _ _ later =>
          cases later with
          | mk _ _ _ _ _ last =>
            simp only [Option.some.injEq,Prod.mk.injEq] at result
            obtain ⟨list,one,two,three,four⟩ := result
            exact ⟨_,_,_,_,call,settled kept three,fun _ => first graph one,only_read graph list,points kept two,
              fun _ => space meter last four⟩

end RustM4.Sheet.SourceSheetMoves.Example
