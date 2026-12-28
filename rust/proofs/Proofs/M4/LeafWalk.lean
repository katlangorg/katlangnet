import Proofs.M4.Leaf

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel

variable {g : graph.Graph} {s : scope.Scopes} {p : prelude.Prelude}
variable {base math a : graph.Algorithm} {i : graph.Instance}
variable {n : graph.Node} {x : graph.Expression}

inductive LeafStage (i : graph.Instance) (p : prelude.Prelude) (a : graph.Algorithm)
    (n : graph.Node) (s : scope.Scopes) : scope.Scopes → Jobs → Prop
  | start : LeafStage i p a n s s (firstTask p i a)
  | read {t : scope.Scopes} {l} (atLevel : t.levels.val[i.val]? = some l)
      (fresh : t.sites.val[n.val]? = some none) (empty : l.occurrences.val = []) :
      LeafStage i p a n s t [.Visit n (sourceEdge i)]
  | tail {t} : LeafStage i p a n s t [.Children n (sourceEdge i) 0#usize]
  | done {t} : LeafStage i p a n s t []

theorem Leaf.queued (input : Leaf g p i a n x) {t l outer jobs}
    (init : Initial s g p base math)
    (slot : Fresh g s ⟨i,p.owner,.Root,a.parameters⟩ a l outer [])
    (wrote : Enrolled g p s ⟨i,p.owner,.Root,a.parameters⟩ a l outer t jobs) :
    LeafStage i p a n s t (jobs ++ []) := by
  obtain ⟨v,k,cs,_,_,set,written,adopted⟩ := wrote.placed
  simp only [Ownership.adopted,input.kind] at adopted
  obtain ⟨targets,targetsAt,eq⟩ := adopted
  rw [targetsAt.unique input.targets,input.members,input.row written] at eq
  subst jobs
  have pos := (List.getElem?_eq_some_iff.mp input.stored).choose
  have bound := (List.getElem?_eq_some_iff.mp input.read).choose
  obtain ⟨blank,u,b,_,_,_,clear,_,shape⟩ := init.levels
  have ne : p.owner.val ≠ i.val := fun e => input.base (UScalar.eq_of_val_eq e.symm)
  have diff : p.math.val ≠ i.val := fun e => input.module (UScalar.eq_of_val_eq e.symm)
  have here := slot.level
  simp [shape,ne,diff,bound] at here
  subst l
  have level : t.levels.val[i.val]? =
      some (layer blank ⟨i,p.owner,.Root,a.parameters⟩ a p v k s.earlier outer t.order) := by
    simp [set,container,ne,shape,bound]
  exact .read level (by simp [wrote.sites,init.sites,pos]) clear

theorem Leaf.reachable (input : Leaf g p i a n x) (data : Outer g p base math)
    (init : Initial s g p base math) {t jobs}
    (path : Prefix g p s (firstTask p i a) t jobs) :
    LeafStage i p a n s t jobs := by
  induction path with
  | refl => exact .start
  | @next t u task ts us pathBefore ev ih =>
    cases ih with
    | start =>
      obtain ⟨l,_,ready,_,free⟩ := input.ready data init
      cases ev with
      | shared old present =>
        have : _ = l := Option.some.inj (old.symm.trans ready.level)
        exact (present (this ▸ free)).elim
      | openLevel slot _ registered =>
        have eq := Option.some.inj (slot.body.symm.trans input.read)
        subst_vars
        exact input.queued init slot registered
    | read here vacant clear =>
      cases ev with
      | present _ old => simp [vacant] at old
      | occurrence read _ _ bound _ =>
        rw [input.stored] at read
        cases read
        have plan : continues g p n (sourceEdge i) x.term = _ := input.step
        rw [plan] at bound
        cases bound
        exact .tail
    | tail =>
      cases ev with
      | last => exact .done
      | child _ _ _ read order index _ =>
        rw [input.stored] at read
        cases read
        rw [input.leaf] at order
        cases order
        simp at index

theorem Leaf.bounded (input : Leaf g p i a n x) (data : Outer g p base math) :
    SafeGraph g p i a base math := by
  intro s init t task ts path
  have wide := RustM2.room
  cases input.reachable data init path with
  | start =>
    obtain ⟨_,_,fresh,before,_⟩ := input.ready data init
    refine .openLevel fresh ?_
    have eq : lexical p ⟨i,p.owner,.Root,a.parameters⟩ a = p.owner := by simp [lexical]
    rw [eq]
    exact before
  | read here vacant clear =>
    exact .occurrence input.stored vacant here input.step (by simp; omega) (by simp [clear]; omega)
  | tail => exact .childrenAt _ _ input.stored input.leaf (by simp) (by simp; omega)

end RustM4.Ownership
