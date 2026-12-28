import Proofs.M4.Spare

/-! All targets of an assignment refer to one unpacking signature.
Its two lists are consecutive. The syntax-side marker and source name
are read by the same primitive as in ordinary pattern lowering. -/

namespace RustM4.Lowering

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {r : lower.Region} {t : Slice U16}

private theorem bindings {it : Iter raw.Pattern} {xs : List raw.Pattern}
    (tail : Rest it xs) (valid : ∀ a ∈ xs, Flat t a)
    (v : Vec graph.Pattern) (index : Words.Indexed g.names)
    (room : g.names.words.val.length + xs.length ≤ Usize.max)
    (space : v.val.length + xs.length ≤ Usize.max) (r : lower.Region) :
    ∃ y w, lower.Region.unpack_loop it r t g v = .ok ({g with names := y},w) ∧
      Words.Indexed y ∧ Words.Embeds g.names y ∧
      y.words.val.length ≤ g.names.words.val.length + xs.length ∧
      w.val.length = v.val.length + xs.length := by
  induction xs generalizing it g v with
  | nil =>
    rw [lower.Region.unpack_loop,exhausted tail,bind_ok]
    exact ⟨_,v,rfl,index,Words.Embeds.refl _,by simp,by simp⟩
  | cons p ps ih =>
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    simp only [List.length_cons] at room space
    have head := valid p (by simp)
    cases p <;> try cases (show False from head)
    case Bind b =>
      obtain ⟨n,y,spell,ok⟩ := Words.part index (by omega) r (show Words.Within t b.name from head)
      let caps := Heads.attributes r b.binder
      let c := Heads.capture n caps.1 caps.2 false .New
      have read : lower.Region.binding r b t g.names = .ok (c,y) := by
        cases eq : b.binder <;> simp [lower.Region.binding,eq,lower.Region.locate,spell,
          c,caps,Heads.attributes,Heads.capture]
      obtain ⟨w,add,eq⟩ := RustM2.push v ⟨.Bind c,none,none⟩ (by omega)
      have := ok.size
      obtain ⟨z,u,run,good,keep,len,amount⟩ :=
        ih (g := {g with names := y}) rest (fun _ m => valid _ (List.mem_cons_of_mem _ m))
          w ok.index (by simp;omega) (by simp [eq];omega)
      change z.words.val.length ≤ y.words.val.length + ps.length at len
      rw [lower.Region.unpack_loop,get]
      exact ⟨z,u,by simp [read,add,run],good,ok.old.trans keep,
        by simp;omega,by simp [amount,eq];omega⟩

theorem unpack {left : Nat} {ps : Slice raw.Pattern} (r : lower.Region) (owner : graph.Instance)
    (start : Prepared g (ps.val.length + 2 + left)) (valid : ∀ a ∈ ps.val, Flat t a) :
    ∃ id u, lower.Region.unpack r ps t g = .ok (id,u) ∧
      Added g u owner [] [] left ∧ id.val = g.patterns.val.length + 1 := by
  have room := start.space.words
  obtain ⟨y,v,read,index,old,len,_⟩ := bindings (rest_start ps) valid (alloc.vec.Vec.new _)
    start.indexed (by omega) (by simp) r
  let a := {g with names := y}
  have before : Added g a owner [] [] (1+(1+left)) := start.table index old (by omega) (by omega) owner
  obtain ⟨contents,b,step,first,pos,size⟩ := before.after.pattern v owner
  obtain ⟨unit,push,_⟩ := RustM2.push (alloc.vec.Vec.new graph.Pattern)
    ⟨.Unpack contents,none,none⟩ (by simp;have := RustM2.room;omega)
  obtain ⟨id,u,save,second,next,_⟩ := first.after.pattern unit owner
  refine ⟨id,u,?_,(before.trans first).trans second,by rw [next,size,pos]⟩
  simp [lower.Region.unpack,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    read]
  rw [step,bind_ok]
  simp [push,save]

end RustM4.Lowering
