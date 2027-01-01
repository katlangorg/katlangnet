import Proofs.M4.SourceSheetExposureShape

/-! No worksheet task can reach a dotted edge or an opening. On a
direct read the only potentially relevant check is for a provider,
which the actual selection excludes. This also accounts for repeated
nodes and bundles, which the check may skip. -/

namespace RustM4.Sheet.SourceSheetExposure

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms

open exposure.checks (Walk)

private abbrev Task := exposure.checks.Task
private abbrev refs (a : Analysis) : signature.roles.References :=
  ⟨a.scopes,a.facts,a.map⟩

private inductive Job (a : Analysis) : Task → Nat → Prop where
  | root {d j r} : Board a d j r → Job a (.Body 0#usize) j
  | decl {m i r} : Declaration a m i r → Job a (.Body i) 3
  | expr {i n d j} : Piece a n d j → Job a (.Expression i n) j
  | localRow {i n r} : Inside a i n r → Job a (.Expression i n) 2
  | callee {i n} : Direct a n → Job a (.Expression i n) 1
  | done {i n k x} : graph.Graph.expr a.program n = .ok x →
      walk.child a.program x.term k = .ok none → Job a (.Children i n k) 1
  | operand {i n x m s d j} : graph.Graph.expr a.program n = .ok x → x.term = .Spread m s →
      Piece a m d j → Job a (.Children i n 0#usize) (2+j)

variable {a : Analysis} {e : exposure.Exposure} {i : graph.Instance} {n : graph.Node}
  {x y : Walk} {w j d k : Nat}

private def Next (a : Analysis) (x y : Walk) (n : Nat) : Prop :=
  y.denied = x.denied ∧ y.paths = x.paths ∧ Agenda (Job a) y.work n

private theorem split_bill {α : Type} {P : α → Nat → Prop} {ns : List α} {n}
    (h : Bill P (ns ++ [n]) w) : ∃ j k, Bill P ns j ∧ P n k ∧ j+k ≤ w := by
  induction ns generalizing w with
  | nil =>
    cases h with
    | cons one _ le => exact ⟨0,_,.nil,one,by omega⟩
  | cons x xs ih =>
    cases h with
    | cons one rest le =>
      obtain ⟨j,k,init,last,bound⟩ := ih rest
      exact ⟨_,k,.cons one init le_rfl,last,by omega⟩

private abbrev RowBill (a : Analysis) (i : graph.Instance) :=
  Bill (fun n => Job a (.Expression i n))

private theorem rows_loop {xs : Slice graph.Node} {p q : walk.Pending Task} {b : Usize}
    (prior : Agenda (Job a) p w) (le : b.val ≤ xs.val.length)
    (bill : RowBill a i (xs.val.take b.val) j) (call : Walk.rows_loop p i xs b = .ok q) :
    Agenda (Job a) q (j+w) := by
  generalize eq : b.val = t at le bill
  induction t generalizing p b w j with
  | zero =>
    have zero : ¬b > 0#usize := by scalar_tac
    rw [Walk.rows_loop,ite_eq_right zero] at call
    cases Result.ok_injective call
    exact prior.more (by omega)
  | succ t ih =>
    have pos : b > 0#usize := by scalar_tac
    have low : (core.num.Usize.saturating_sub b 1#usize).val = t := by
      simp [RustM3.sub_val,eq]
    have lt : t < xs.val.length := by omega
    rw [List.take_succ_eq_append_getElem lt] at bill
    obtain ⟨j',k,init,one,bound⟩ := split_bill bill
    rw [Walk.rows_loop,ite_eq_left pos] at call
    simp only [lift,bind_ok,fetch,low,List.getElem?_eq_getElem lt] at call
    obtain ⟨_,push,call⟩ := returned call
    exact (ih (prior.push one push) call low lt.le init).more (by omega)

private theorem rows {r ns} (prior : Agenda (Job a) x.work w)
    (bundleAt : Bundle a.program r ns) (bill : RowBill a i ns j)
    (call : Walk.rows x a.program i r = .ok y) : Next a x y (j+w) := by
  obtain ⟨xs,get,eq⟩ := bundle bundleAt
  rw [Walk.rows] at call
  obtain ⟨⟨b,_⟩,_,call⟩ := returned call
  cases b with
  | false =>
    cases Result.ok_injective call
    exact ⟨rfl,rfl,prior.more (by omega)⟩
  | true =>
    simp only [uncurry_apply_pair,↓reduceIte,get,bind_ok] at call
    obtain ⟨p,run,call⟩ := returned call
    cases Result.ok_injective call
    exact ⟨rfl,rfl,rows_loop prior (by simp) (by simpa [eq] using bill) run⟩

private theorem slots {ns} (i : graph.Instance) (h : Items a ns d j) : RowBill a i ns j := by
  induction ns generalizing d j with
  | nil => cases h; exact .nil
  | cons n ns ih =>
    cases h with
    | cons one rest => exact .cons (.expr one) (ih rest) le_rfl

private theorem provided {k' : Option exposure.checks.Denied} (t : scope.Index graph.Node)
    (e : exposure.Exposure) (h : Direct a n)
    (call : exposure.checks.Exposure.provided e a.program (refs a) t i n = .ok k') :
    k' = none := by
  obtain ⟨_,_,_,_,_,selected⟩ := h
  rw [exposure.checks.Exposure.provided] at call
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · simp only [selected,bind_ok] at call
    exact (Result.ok_injective call).symm
  exact (Result.ok_injective call).symm

private theorem value {v z} (prior : Agenda (Job a) x.work w)
    (get : graph.Graph.expr a.program n = .ok z) (atom : Atom z.term v)
    (call : Walk.visit x a.program (refs a) e i n = .ok y) : Next a x y (1+w) := by
  rw [Walk.visit] at call
  obtain ⟨⟨b,_⟩,_,call⟩ := returned call
  cases b with
  | false => cases Result.ok_injective call; exact ⟨rfl,rfl,prior.more (by omega)⟩
  | true =>
    simp only [uncurry_apply_pair,↓reduceIte,get,bind_ok] at call
    generalize form : z.term = term at atom call
    cases atom <;> obtain ⟨_,push,call⟩ := returned call <;> cases Result.ok_injective call <;>
      exact ⟨rfl,rfl,prior.push (.done get (by rw [form]; rfl)) push⟩

private theorem visit (prior : Agenda (Job a) x.work w) (piece : Piece a n d j)
    (call : Walk.visit x a.program (refs a) e i n = .ok y) :
    ∃ k, Next a x y k ∧ 1+k ≤ j+w := by
  cases piece with
  | atom get atom => exact ⟨_,value prior get atom call,by omega⟩
  | spread get form below =>
    rw [Walk.visit] at call
    obtain ⟨⟨b,_⟩,_,call⟩ := returned call
    cases b with
    | false => cases Result.ok_injective call; exact ⟨w,⟨rfl,rfl,prior⟩,by omega⟩
    | true =>
      simp only [uncurry_apply_pair,↓reduceIte,get,bind_ok,form] at call
      obtain ⟨_,push,call⟩ := returned call
      cases Result.ok_injective call
      exact ⟨_,⟨rfl,rfl,prior.push (.operand get form below) push⟩,by omega⟩
  | call get form direct bundleAt items =>
    rw [Walk.visit] at call
    obtain ⟨⟨b,idx⟩,_,call⟩ := returned call
    cases b with
    | false => cases Result.ok_injective call; exact ⟨w,⟨rfl,rfl,prior⟩,by omega⟩
    | true =>
      simp only [uncurry_apply_pair,↓reduceIte,get,bind_ok,form] at call
      obtain ⟨v,run,call⟩ := returned call
      obtain ⟨_,push,call⟩ := returned call
      cases Result.ok_injective call
      obtain ⟨same,clock,next⟩ := rows (x := {x with nodes := idx}) prior bundleAt (slots i items) run
      exact ⟨_,⟨same,clock,next.push (.callee direct) push⟩,by omega⟩

private inductive Members (a : Analysis) : List graph.Member → Nat → Prop where
  | none : Members a [] 0
  | one {m i r} : Declaration a m i r → Members a [m] 3

private theorem members {v : alloc.vec.Vec graph.Member}
    (prior : Agenda (Job a) x.work w) (ms : Members a v.val j)
    (call : Walk.enter_loop0 x a.program i v (alloc.vec.Vec.len v) = .ok y) :
    Next a x y (j+w) := by
  generalize eq : v.val = vs at ms
  cases ms with
  | none =>
    have zero : alloc.vec.Vec.len v = 0#usize := UScalar.eq_of_val_eq (by simp [eq])
    rw [zero,Walk.enter_loop0,ite_eq_right (by simp)] at call
    cases Result.ok_injective call
    exact ⟨rfl,rfl,by simpa using prior⟩
  | one decl =>
    have len : alloc.vec.Vec.len v = 1#usize := UScalar.eq_of_val_eq (by simp [eq])
    obtain ⟨p,get,id⟩ := decl.member
    obtain ⟨z,_,body,_,whole,_⟩ := decl.body
    have down : core.num.Usize.saturating_sub 1#usize 1#usize = 0#usize :=
      UScalar.eq_of_val_eq (by simp [RustM3.sub_val])
    rw [len,Walk.enter_loop0,ite_eq_left (by scalar_tac)] at call
    simp only [lift,bind_ok,down,fetch,deref_val,eq,show (0#usize : Usize).val = 0 from rfl,
      List.getElem?_cons_zero,get,Walk.declaration,id,body,whole,Bool.false_eq_true,↓reduceIte] at call
    obtain ⟨_,declaration,call⟩ := returned call
    obtain ⟨_,push,done⟩ := returned declaration
    cases Result.ok_injective done
    rw [Walk.enter_loop0,ite_eq_right (by simp)] at call
    cases Result.ok_injective call
    exact ⟨rfl,rfl,prior.push (.decl decl) push⟩

private theorem enter {b : graph.Algorithm} {v}
    (prior : Agenda (Job a) x.work w) (body : graph.Graph.body a.program i = .ok b)
    (kind : b.kind = .Inferred ∨ b.kind = .Written)
    (opens : Bundle a.program b.opens []) (output : Bundle a.program b.output [n])
    (row : Job a (.Expression i n) j) (ms : Members a b.properties.val v)
    (call : Walk.enter x a.program a.scopes i = .ok y) : Next a x y (v+(j+w)) := by
  rw [Walk.enter] at call
  obtain ⟨before,_,call⟩ := returned call
  split at call
  · cases Result.ok_injective call; exact ⟨rfl,rfl,prior.more (by omega)⟩
  obtain ⟨⟨used,idx⟩,_,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  split at call
  case' isFalse => cases Result.ok_injective call; exact ⟨rfl,rfl,prior.more (by omega)⟩
  obtain ⟨u,first,call⟩ := returned call
  have added : Next a x u (j+w) := by
    have one : RowBill a i [n] j := .cons row (.nil (n := 0)) (by omega)
    rcases kind with h|h <;> simp only [Walk.contents,body,bind_ok,h] at first <;>
      exact rows (x := {x with bodies := idx}) prior output one first
  obtain ⟨xs,get,nil⟩ := bundle opens
  have zero : Slice.len xs = 0#usize := UScalar.eq_of_val_eq (by simp [nil])
  simp only [body,get,bind_ok,zero] at call
  obtain ⟨z,run,call⟩ := returned call
  rw [Walk.enter_loop1,ite_eq_right (by simp),bind_ok,Walk.enter_loop2,
    ite_eq_right (by simp)] at call
  cases Result.ok_injective call
  obtain ⟨same,clock,next⟩ := members added.2.2 ms run
  exact ⟨same.trans added.1,clock.trans added.2.1,next⟩

private theorem step {task} (prior : Agenda (Job a) x.work w) (job : Job a task j)
    (call : Walk.step x a.program (refs a) e task = .ok y) :
    ∃ k, Next a x y k ∧ 1+k ≤ j+w := by
  unfold Walk.step at call
  cases job with
  | root board =>
    cases board with
    | literal main props _ piece =>
      exact ⟨_,enter prior main.body (.inl main.kind) main.opens main.output (.expr piece)
        (by rw [props]; exact .none : Members a _ 0) call,by omega⟩
    | application main props _ piece decl =>
      exact ⟨_,enter prior main.body (.inl main.kind) main.opens main.output (.expr piece)
        (by rw [props]; exact .one decl : Members a _ 3) call,by omega⟩
  | decl decl =>
    obtain ⟨_,_,body,kind,_,props,opens,output,item⟩ := decl.body
    exact ⟨_,enter prior body (.inr kind) opens output (.localRow item)
      (by rw [props]; exact .none : Members a _ 0) call,by omega⟩
  | expr piece => exact visit prior piece call
  | localRow item =>
    cases item with
    | atom get atom => exact ⟨_,value prior get atom call,by omega⟩
    | localUse get form _ =>
      dsimp only at call
      rw [Walk.visit] at call
      obtain ⟨⟨b,_⟩,_,call⟩ := returned call
      cases b with
      | false => cases Result.ok_injective call; exact ⟨w,⟨rfl,rfl,prior⟩,by omega⟩
      | true =>
        simp only [uncurry_apply_pair,↓reduceIte,get,bind_ok,form] at call
        obtain ⟨_,push,call⟩ := returned call
        cases Result.ok_injective call
        exact ⟨_,⟨rfl,rfl,prior.push (.done get (by rw [form]; rfl)) push⟩,by omega⟩
  | callee h =>
    obtain ⟨_,_,_,get,form,_⟩ := id h
    dsimp only at call
    rw [Walk.visit] at call
    obtain ⟨⟨b,_⟩,_,call⟩ := returned call
    cases b with
    | false => cases Result.ok_injective call; exact ⟨w,⟨rfl,rfl,prior⟩,le_rfl⟩
    | true =>
      simp only [uncurry_apply_pair,↓reduceIte,get,form,bind_ok] at call
      obtain ⟨issue,check,call⟩ := returned call
      rw [provided _ _ h check,Walk.note] at call
      cases Result.ok_injective call
      exact ⟨w,⟨rfl,rfl,prior⟩,le_rfl⟩
  | done get stop =>
    simp only [get,stop,bind_ok] at call
    cases Result.ok_injective call
    exact ⟨w,⟨rfl,rfl,prior⟩,le_rfl⟩
  | operand get form below =>
    simp only [get,bind_ok,form,walk.child,walk.unary,↓reduceIte,lift] at call
    obtain ⟨_,first,call⟩ := returned call
    obtain ⟨_,second,call⟩ := returned call
    cases Result.ok_injective call
    have tail := prior.push (.done get (by
      rw [form,walk.child,walk.unary,ite_eq_right (by
        intro h
        have eq := congrArg UScalar.val h
        rw [RustM3.add_val _ _ (by scalar_tac)] at eq
        simp at eq)])) first
    exact ⟨_,⟨rfl,rfl,tail.push (.expr below) second⟩,by omega⟩

private def loop (a : Analysis) (e : exposure.Exposure) (x : Walk) :=
  exposure.checks.Exposure.check_loop e.complete e.members e.provisional e.rows e.levels e.solved
    a.program a.scopes.levels a.scopes.order a.scopes.earlier a.scopes.start a.scopes.regions
    a.scopes.unused a.scopes.sites a.scopes.properties a.scopes.captures a.scopes.inferred
    a.scopes.excluded a.scopes.indexed a.scopes.module_reads a.facts a.map x

private theorem walk {ds z} (prior : Agenda (Job a) x.work j)
    (call : loop a e x = .ok (ds,z)) :
    ds = x.denied ∧ Pays x.paths.clock z.clock j 0 := by
  induction j using Nat.strong_induction_on generalizing x with
  | ind j ih =>
    rw [loop,exposure.checks.Exposure.check_loop] at call
    obtain ⟨⟨o,p⟩,pop,call⟩ := returned call
    cases o with
    | none =>
      cases Result.ok_injective call
      exact ⟨rfl,(Pays.zero _).more (by omega) le_rfl⟩
    | some task =>
      obtain ⟨k,w,job,rest,bound⟩ := prior.pop pop
      obtain ⟨⟨b,t⟩,tick,call⟩ := returned call
      cases b with
      | false =>
        cases Result.ok_injective call
        have pos : 0 < k := by
          cases job with
          | root board => cases board <;> omega
          | expr piece => cases piece <;> omega
          | _ => omega
        exact ⟨rfl,(debit tick).more (by omega) le_rfl⟩
      | true =>
        obtain ⟨v,run,call⟩ := returned call
        let u := {x with work := p,paths := {x.paths with clock := t}}
        obtain ⟨q,⟨denied,paths,next⟩,le⟩ := step (x := u) (e := e) rest job run
        obtain ⟨same,paid⟩ := ih q (by omega) next call
        rw [paths] at paid
        exact ⟨same.trans denied,((debit tick).trans paid).more (by omega) le_rfl⟩

/-- The check returns no denied paths, independently of the meter,
the published requirements, the role tables and the selection. -/
theorem no_denials {d j r ds m t} (h : Board a d j r)
    (call : exposure.checks.Exposure.check e a.program ⟨a.scopes,a.facts,a.map⟩ a.selection 0#usize m =
      .ok (ds,t)) :
    ds.val = [] ∧ Pays m t j 0 := by
  rw [exposure.checks.Exposure.check] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨p,new,call⟩ := returned call
  obtain ⟨index,_,call⟩ := returned call
  obtain ⟨targets,_,call⟩ := returned call
  obtain ⟨c,made,call⟩ := returned call
  obtain ⟨p',push,call⟩ := returned call
  obtain ⟨⟨v,z⟩,run,call⟩ := returned call
  cases Result.ok_injective call
  let x : Walk := ⟨p',index,index,index,targets,alloc.vec.Vec.new _,c⟩
  have work : Agenda (Job a) x.work j := (Agenda.fresh new).push (.root h) push
  obtain ⟨same,paid⟩ := walk (e := e) (x := x) work run
  have clock : c.clock = m := by
    rw [exposure.crossing.Crossings.new] at made
    obtain ⟨_,_,made⟩ := returned made
    obtain ⟨_,_,made⟩ := returned made
    cases Result.ok_injective made
    rfl
  refine ⟨by rw [same]; rfl,?_⟩
  change Pays c.clock _ _ _ at paid
  rwa [clock] at paid

/-- A read check on the completed worksheet keeps the entire report.
The work bound applies even to a return with an exhausted meter. -/
theorem read_check {d j r m n c} (h : Board a d j r)
    (call : check_reads {a with exposure := e, meter := m, reports := n} 0#usize = .ok c) :
    c.reports = n ∧ Pays m c.meter j 0 := by
  rw [check_reads] at call
  obtain ⟨⟨ds,t⟩,run,call⟩ := returned call
  obtain ⟨empty,paid⟩ := no_denials (m := m) (e := e) h run
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · have rest : Rest (α := exposure.checks.Denied) ⟨alloc.vec.Vec.deref ds,0⟩ [] := by
      simp [Rest,empty]
    obtain ⟨_,denials,call⟩ := returned call
    rw [reports.Reports.denials,core.slice.Slice.iter,bind_ok,
      reports.Reports.denials_loop,exhausted rest,bind_ok] at denials
    cases Result.ok_injective denials
    cases Result.ok_injective call
    exact ⟨rfl,paid⟩
  cases Result.ok_injective call
  exact ⟨rfl,paid⟩

end RustM4.Sheet.SourceSheetExposure
