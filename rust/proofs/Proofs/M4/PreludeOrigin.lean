import Proofs.M4.Acquired
import Proofs.M4.CallerTables
import Relations.M4.Completion

/-! The two empty vectors at address zero are allocated before lowering
the root. Registration of operations, loading, sharing and insertion of
the recovery body cannot repurpose those addresses. The namespace
proofs below read the actual property lists in the resulting graph. -/

namespace RustM4.SourceImage

open Aeneas.Std katlang_kernel Ownership

variable {g h : graph.Graph} {p : prelude.Prelude} {ops : Slice prelude.Operation}
variable {inputs : Option modules.source.Inputs}

structure Reserved (g : graph.Graph) : Prop where
  rows : containsRows g 0#usize []
  signature : NamesAt g 0#usize []

theorem Reserved.empty {g} (first : graph.Graph.empty = .ok g) : Reserved g := by
  obtain ⟨_,init,_,_,_,_,_,rows,patterns⟩ := Lowering.start
  cases Result.ok_injective (init.symm.trans first)
  have atZero {α : Type} {v : List (alloc.vec.Vec α)} (read : v.map (·.val) = [[]]) :
      ∃ xs, v[0]? = some xs ∧ xs.val = [] := by
    cases v with
    | nil => cases read
    | cons x ys => exact ⟨x,rfl,(List.cons.inj read).1⟩
  obtain ⟨xs,get,eq⟩ := atZero patterns
  exact ⟨atZero rows,xs,get,by rw [eq]; exact .empty⟩

theorem Reserved.kept (r : Reserved g) (stay : Lowering.Existing g h) : Reserved h := by
  obtain ⟨v,read,eq⟩ := r.rows
  obtain ⟨xs,get,full⟩ := r.signature
  refine ⟨⟨v,stay.rows _ _ read,eq⟩,xs,stay.heads _ _ get,?_⟩
  generalize xs.val = ys at full ⊢
  cases full
  exact .empty

theorem Preserved.reserved (stay : Preserved g h) (r : Reserved g) : Reserved h :=
  r.kept ⟨stay.2.2.2.2.1,stay.2.2.2.2.2.1⟩

theorem History.reserved {rs state units events} (log : History rs state g h units events)
    (r : Reserved g) : Reserved h := by
  induction log with
  | base => exact r
  | words _ _ ih => exact ih.kept ⟨Lowering.Keeps.refl _,Lowering.Keeps.refl _⟩
  | pending _ _ change ih =>
    obtain ⟨_,_,_,rfl,_⟩ := change
    exact ih.kept ⟨Lowering.Keeps.refl _,Lowering.Keeps.refl _⟩
  | source _ _ _ _ _ _ append change ih =>
    obtain ⟨_,_,_,rfl,_⟩ := change
    exact (append.2.2.1.reserved ih).kept ⟨Lowering.Keeps.refl _,Lowering.Keeps.refl _⟩
  | splice _ _ _ update ih =>
    obtain ⟨_,_,holder,_,_,_,_,replaced,_⟩ := update
    cases holder <;> obtain ⟨_,_,_,rfl,_⟩ := replaced <;>
      exact ih.kept ⟨Lowering.Keeps.refl _,Lowering.Keeps.refl _⟩

theorem Acquired.reserved {t cap d profile l}
    (read : parser.parse t cap profile = .ok d)
    (storage : Completion.ParserStorage) (source : Acquired t d profile ops inputs l) :
    Reserved l.program := by
  obtain ⟨_,_,_,_,_,first,append,_,_,_,_,install,_,history,_,_,_,_,_,_,_,finish,_⟩ := source
  obtain ⟨_,_,parse,init,budget,_⟩ := storage t cap profile
  cases Result.ok_injective (parse.symm.trans read)
  cases Result.ok_injective (init.symm.trans first)
  obtain ⟨_,start,index,count,_⟩ := Lowering.start
  cases Result.ok_injective (start.symm.trans first)
  obtain ⟨_,kept,run,_⟩ := Lowering.append_keep index count budget
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective (run.symm.trans append))
  exact finish.reserved (history.reserved (install.reserved ((Reserved.empty first).kept kept)))

private theorem each {α β} {R : α → β → Prop} {xs ys} (rel : List.Forall₂ R xs ys)
    {b} (hit : b ∈ ys) : ∃ a, R a b := by
  induction rel with
  | nil => cases hit
  | cons head _ ih =>
    rcases List.mem_cons.mp hit with rfl | rest
    · exact ⟨_,head⟩
    exact ih rest

private theorem offer {owner e pair} (off : Offers g owner e pair) : HolderCost g pair.1 0 := by
  obtain ⟨⟨_,_,m⟩,b,_,body,_,_,_,assignment,_⟩ := off
  exact ⟨_,b,m,body,by simp [beforeAssignment,assignment]⟩

private theorem offers {owner es pairs} (items : List.Forall₂ (Offers g owner) es pairs) :
    ∀ x ∈ pairs.map Prod.fst, HolderCost g x 0 := by
  intro x mem
  obtain ⟨pair,atPair,rfl⟩ := List.mem_map.mp mem
  obtain ⟨_,seen⟩ := each items atPair
  exact offer seen

private theorem bare {i props} (zero : Reserved g) (group : Native g i .Namespace [] props)
    (known : ∀ m ∈ props, HolderCost g m 0) :
    ∃ b, Bare g i b ∧ b.properties.val = props := by
  obtain ⟨b,_,body,_,_,_,_,_,fields,_,out,_⟩ := group
  have all {ms : List graph.Member} (access : ∀ m ∈ ms, HolderCost g m 0) :
      ∃ costs, List.Forall₂ (HolderCost g) ms costs ∧ costs.sum = 0 := by
    induction ms with
    | nil => exact ⟨[],.nil,rfl⟩
    | cons m ms ih =>
      obtain ⟨cs,ok,eq⟩ := ih (fun x mem => access x (List.mem_cons_of_mem _ mem))
      exact ⟨0::cs,.cons (access m (by simp)) ok,by simp [eq]⟩
  exact ⟨b,⟨body,by rw [out]; exact zero.rows,by rw [fields]; exact all known⟩,fields⟩

/-- The catalogued prelude has two distinct lexical owners, each with
an empty written body. A mathematical alias and its target name the same
non-holder. This includes all extra operations supplied by the caller. -/
theorem Catalogue.outer (cat : Catalogue g p ops) (fit : CallerTables.Fits ops inputs)
    (zero : Reserved g) : ∃ base math, Outer g p base math := by
  obtain ⟨_,_,_,_,builtins,directive,m,pairs,extra,standardAt,load,mathAt,paired,
    supplied,top,math,distinct⟩ := cat
  have separate : p.owner ≠ p.math := by
    intro eq
    exact (List.nodup_cons.mp distinct).1 (List.mem_cons.mpr (.inl eq))
  have onMath : ∀ k ∈ pairs.map Prod.fst, HolderCost g k 0 := by
    intro k hit
    obtain ⟨x,mem,rfl⟩ := List.mem_map.mp hit
    obtain ⟨_,off,_⟩ := each paired mem
    exact offer off
  have direct : ∀ k ∈ pairs.map (·.2.1), HolderCost g k 0 := by
    intro k hit
    obtain ⟨x,mem,rfl⟩ := List.mem_map.mp hit
    obtain ⟨_,⟨_,body,_,read,_,_,_,assignment,_⟩,_,_,atMember⟩ := each paired mem
    exact ⟨_,body,atMember,read,by simp [beforeAssignment,assignment]⟩
  have declaration : HolderCost g m 0 := by
    obtain ⟨_,_,hit⟩ := mathAt
    obtain ⟨b,_,body,_,_,_,noneAt,_⟩ := math
    exact ⟨_,b,hit,body,by simp [beforeAssignment,noneAt]⟩
  obtain ⟨base,baseAt,fields⟩ := bare zero top (by
    intro x hit
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with ((built | (rfl | rfl)) | pair) | also
    · exact offers standardAt _ built
    · exact offer load
    · exact declaration
    · exact direct _ pair
    · exact offers supplied _ also)
  obtain ⟨group,groupAt,ids⟩ := bare zero math onMath
  refine ⟨base,group,separate,zero.signature,baseAt,groupAt,?_⟩
  have first : standard.length = 22 := rfl
  have second : functions.length = 21 := rfl
  have limit := (CallerTables.room fit).1
  simp only [fields,ids,List.length_append,List.length_cons,List.length_nil,List.length_map,
    ←standardAt.length_eq,←paired.length_eq,←supplied.length_eq,first,second]
  omega

theorem Acquired.outer {t cap d profile l} (read : parser.parse t cap profile = .ok d)
    (storage : Completion.ParserStorage) (fit : CallerTables.Fits ops inputs)
    (source : Acquired t d profile ops inputs l) :
    ∃ base math, Outer l.program l.prelude base math := by
  have zero := source.reserved read storage
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cat,_⟩ := source
  exact cat.outer fit zero

end RustM4.SourceImage
