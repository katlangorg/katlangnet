import Proofs.M4.SpareBodies
import Proofs.M4.Unpack

/-! The holder, packed signature, helper and wrapper have distinct
jobs. The production loop creates one wrapper for every written target
while preserving every earlier slot, even in unrelated scopes. -/

namespace RustM4.Lowering

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {r : lower.Region} {t : Slice U16}
  {owner : graph.Instance} {left : Nat}

theorem Prepared.spend (n : Nat) (s : Prepared g (n+1+left)) : Prepared g (1+(n+left)) :=
  s.restrict (by omega)

theorem declared_member {p : graph.Property} {m : graph.Member} {u : graph.Graph}
    (s : Prepared g (1+left)) (pos : p.owner.val < g.bodies.val.length)
    (run : graph.Graph.declare g p = .ok (m,u)) : u.members.val[m.val]? = some p := by
  have space := s.space.members
  have room : g.members.val.length < Usize.max := by omega
  obtain ⟨_,_,call,post⟩ := publish p pos s.counted room
  cases Result.ok_injective (run.symm.trans call)
  obtain ⟨z,atZ,decl⟩ := post.property
  have eq : m = z := UScalar.eq_of_val_eq ((appended pos s.counted room run).2.trans atZ.symm)
  rw [eq]
  exact decl.1

theorem Added.classified {u ms} (add : Added g u owner ms [] left) : Classified g u :=
  fun i a h _ => add.steady i a h (by simp)

theorem target (b : raw.Binding) (source : graph.Property) (sigId : graph.Patterns)
    (start : Prepared g (11+left)) (ownerAt : owner.val < g.bodies.val.length)
    (word : Words.Within t b.name) {it j : Cursor raw.Pattern}
    (next : core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter raw.Pattern) it =
        .ok (some (it.count,.Bind b),j)) (r : lower.Region) :
    ∃ m u, lower.Region.assignment_loop it r owner source t g sigId =
          lower.Region.assignment_loop j r owner source t u sigId ∧
        Added g u owner [m] [] left ∧ CoreView.Target r t u owner source.name sigId b m := by
  obtain ⟨n,y,spell,ok⟩ := Words.part start.indexed
    (by have := start.space.words;omega) r word
  let a := {g with names := y}
  have named : Added g a owner [] [] (10+left) := (start.spend 10).word ok owner
  obtain ⟨helper,g₁,reserve,h₁,atH,readH⟩ :=
    (named.after.spend 9).newBody .Written owner
  obtain ⟨value,g₂,emit,h₂,f₂,atValue⟩ := (h₁.after.spend 8).node owner (.Read n)
  obtain ⟨output,g₃,single,h₃,f₃,ys,atOutput,singleValue⟩ := (h₂.after.spend 7).singleton owner value
  rw [←f₂,←f₃] at readH
  let binding := {unused a.next_identity .Written with
    parameters := sigId, output, assignment := some (graph.Deconstruction.Helper sigId it.count)}
  let w := put g₃ helper binding
  have asHelper : Added a w owner [] [] (7+left) :=
    ((h₁.trans h₂).trans h₃).filled atH.ge binding rfl
  obtain ⟨projection,g₄,make,h₄,atP,readP⟩ :=
    (asHelper.after.spend 6).newBody .Inferred owner
  obtain ⟨callee,g₅,block,h₅,f₅,atBlock⟩ := (h₄.after.spend 5).node owner (.Block helper)
  obtain ⟨arg,g₆,read,h₆,f₆,atRead⟩ := (h₅.after.spend 4).node owner (.Read source.name)
  obtain ⟨args,g₇,form,h₇,f₇,xs,supply,singleArg⟩ := (h₆.after.spend 3).singleton owner arg
  obtain ⟨call,g₈,invoke,h₈,f₈,atCall⟩ := (h₇.after.spend 2).node owner (.Call callee args)
  obtain ⟨rows,g₉,wrap,h₉,f₉,rs,atRows,one⟩ := (h₈.after.spend 1).singleton owner call
  rw [←f₅,←f₆,←f₇,←f₈,←f₉] at readP
  let wrapper := {unused w.next_identity .Inferred with
    output := rows, assignment := some (graph.Deconstruction.Projection source.body it.count)}
  let z := put g₉ projection wrapper
  have asProjection : Added w z owner [] [] (1+left) :=
    (((((h₄.trans h₅).trans h₆).trans h₇).trans h₈).trans h₉).filled atP.ge wrapper rfl
  have before : Added g z owner [] [] (1+left) := (named.trans asHelper).trans asProjection
  let p : graph.Property := ⟨owner,n,some ⟨r.unit,b.name⟩,projection,false,none⟩
  obtain ⟨m,u,save,done⟩ := before.after.published p (ownerAt.trans_le before.grows.length)
  refine ⟨m,u,?_,before.trans done,?_⟩
  · rw [lower.Region.assignment_loop,next,bind_ok]
    simp [spell]
    rw [reserve,bind_ok]
    simp [emit,single,edit readH]
    rw [make,bind_ok]
    simp [block,read,form,invoke,wrap,edit readP,lower.Region.locate]
    rw [save,bind_ok]
    rfl
  · have helperAt : w.bodies.val[helper.val]? = some binding := put_self readH binding
    have projectionAt : z.bodies.val[projection.val]? = some wrapper := put_self readP wrapper
    have rest := asProjection.trans done
    obtain ⟨x,found,record⟩ := done.grows.bodies _ _ projectionAt
    obtain ⟨y,held,old⟩ := rest.grows.bodies _ _ helperAt
    obtain ⟨y',held',head⟩ := rest.classified _ _ helperAt (by simp [binding,unused])
    cases Option.some.inj (held.symm.trans held')
    have member := declared_member before.after (ownerAt.trans_le before.grows.length) save
    have origin : Words.Spells a.names n (Words.SourceWord t b.name) := ok.«name»
    refine ⟨n,projection,helper,x,y,call,callee,arg,value,args,rs,xs,ys,member,
      (asHelper.trans rest).grows.words _ _ origin,found,?_,one,
      done.grows.nodes _ _ (h₉.grows.nodes _ _ atCall),
      done.grows.nodes _ _ ((((h₆.trans h₇).trans h₈).trans h₉).grows.nodes _ _ atBlock),
      done.grows.rows _ _ ((h₈.trans h₉).grows.rows _ _ supply),singleArg,
      done.grows.nodes _ _ (((h₇.trans h₈).trans h₉).grows.nodes _ _ atRead),
      held,head.kind,head.parameters,?_,singleValue,rest.grows.nodes _ _ (h₃.grows.nodes _ _ atValue)⟩
    · rw [record.output]
      exact done.grows.rows _ _ atRows
    · rw [old.output]
      exact rest.grows.rows _ _ atOutput

theorem targets_all {it : Cursor raw.Pattern} {xs : List raw.Pattern}
    (tail : Rest it.iter xs) (amount : it.count.val + xs.length ≤ Usize.max)
    (valid : ∀ a ∈ xs, Flat t a) (source : graph.Property) (sigId : graph.Patterns)
    (start : Prepared g (11*xs.length+left)) (ownerAt : owner.val < g.bodies.val.length)
    (r : lower.Region) :
    ∃ u ms, lower.Region.assignment_loop it r owner source t g sigId = .ok u ∧
      Added g u owner ms [] left ∧ ms.length = xs.length ∧
      CoreView.Targets r t u owner source.name sigId xs ms := by
  induction xs generalizing it g with
  | nil =>
    rw [lower.Region.assignment_loop,last tail,bind_ok]
    exact ⟨g,[],rfl,Added.refl (by simpa using start) _,rfl,.nil⟩
  | cons p ps ih =>
    obtain ⟨j,next,rest,count⟩ := RustM4.advance (it := it) tail amount
    simp only [List.length_cons] at amount start
    have head := valid p (by simp)
    cases p <;> try cases (show False from head)
    case Bind b =>
      obtain ⟨m,h,step,first,linked⟩ := target b source sigId
        (start.restrict (show 11+(11*ps.length+left) ≤ _ by omega)) ownerAt
        (show Words.Within t b.name from head) next r
      obtain ⟨u,ms,run,final,size,all⟩ := ih rest (by omega)
        (fun _ m => valid _ (List.mem_cons_of_mem _ m)) first.after
        (ownerAt.trans_le first.grows.length)
      exact ⟨u,m::ms,step.trans run,first.trans final,by simp [size],
        .cons (linked.later final.grows final.classified) all⟩

end RustM4.Lowering
