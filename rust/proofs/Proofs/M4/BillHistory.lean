import Proofs.M4.BillSource
import Proofs.M4.BillPrelude
import Proofs.M4.BillSeparate

/-! A module that contributed no root cannot allocate a body.
Marking existing bodies as pending leaves the rows in place.
Derive the separation bound from the actual acquisition image,
including the final recovery slot. -/

namespace RustM4.Configured.Absent.Bill

open Aeneas.Std katlang_kernel Ownership SourceImage Unloaded

variable {g h : graph.Graph} {d : raw.Document} {l : Loaded}
  {t : Slice U16} {ops : Slice prelude.Operation} {cap : Usize} {profile : reader.Profile}
  {inputs : Option modules.source.Inputs}

theorem no_root (image : Acquired t d profile ops inputs l)
    (localOnly : Local l inputs) : NoUnit l.modules := by
  rcases localOnly with rfl | unused
  · have supplied : ∀ {xs w s}, Selects xs w s → xs ≠ [] := by
      intro xs w s selection
      cases selection <;> simp
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,parsed,_⟩ := image
    intro unit s source
    obtain ⟨_,_,_,_,selection,_⟩ := parsed s (List.mem_of_getElem? source.2)
    exact (supplied selection rfl).elim
  exact unused

theorem Post.mark {i} (change : Marked g h i none) : Post g h := by
  obtain ⟨a,bs,get,rfl,set⟩ := change
  refine Post.fromStep (m := free)
    (Step.put get {a with pending := true} rfl set ?_ ?_) ?_
  · simp [RowStorage.branches,free]
  · simp [pair,free]
  exact fun _ live =>
    ⟨previous get {a with pending := true} set rfl live,Int.le_refl _⟩

theorem Post.history {state : modules.source.Modules} {units events resources}
    (path : History resources state g h units events)
    (unused : NoUnit state) : units = [] ∧ Post g h := by
  induction path with
  | base => exact ⟨rfl,.refl _⟩
  | words _ _ ih => exact ⟨ih.1,ih.2.trans (.names _ _)⟩
  | pending _ _ change ih => exact ⟨ih.1,ih.2.trans (.mark change)⟩
  | source _ _ src _ root _ _ _ _ => simp [unused _ _ src] at root
  | splice _ mem _ _ ih => simp [ih.1] at mem

theorem acquired (read : parser.parse t cap profile = .ok d)
    (fit : CallerTables.Fits ops inputs)
    (image : Acquired t d profile ops inputs l) (localOnly : Local l inputs) :
    Safe l.program := by
  have unused := no_root image localOnly
  obtain ⟨_,_,again,start,budget,_⟩ := ParserRoom.Meter.parser_storage t cap profile
  cases Result.ok_injective (again.symm.trans read)
  obtain ⟨_,_,_,stage⟩ := SourceImage.initial start budget (sufficient (allocation_room read) fit)
  obtain ⟨_,_,_,_,_,blank,put,_,_,_,build,_,_,path,_,_,_,_,_,store,_⟩ := image
  cases Result.ok_injective (blank.symm.trans start)
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective (stage.appended.symm.trans put))
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective (stage.install.symm.trans build))
  have before := (Post.install stage.install).keeps (lowered stage read)
  have joined := (Post.history path unused).2.keeps before
  exact (Post.slot store).1.keeps joined

end RustM4.Configured.Absent.Bill
