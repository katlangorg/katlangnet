import Proofs.M4.ResourceRegister
import Proofs.M4.Document

/-! Initial loader storage grows at most once per resource spelling
and once per resource in each of the active and cached arrays. -/

namespace RustM4.SourceImage.Resources

open Aeneas.Std katlang_kernel RustM2

def count (rs : List Resource) :=
  rs.length + (rs.map (·.aliases.val.length)).sum

variable {g : graph.Graph} {t : Table} {rs xs : List Resource}
  {it : Cursor Resource} {active : Vec Bool} {cache : Vec (Option graph.Unit)}

theorem populate (s : Complete g.names t rs) (rest : Rest it.iter xs)
    (id : it.count.val = rs.length) (flags : active.val = List.replicate rs.length false)
    (saved : cache.val = List.replicate rs.length none)
    (bound : rs.length + xs.length ≤ Usize.max)
    (room : g.names.words.val.length + count xs ≤ Usize.max)
    (space : t.entries.val.length + count xs ≤ Usize.max) :
    ∃ (names : graph.Names) (targets : Table) (a : Vec Bool) (c : Vec (Option graph.Unit)),
      modules.acquire.Loader.new_loop0 it g t active cache =
      .ok ({g with names},targets,a,c) ∧ Complete names targets (rs ++ xs) ∧
      Words.Embeds g.names names ∧ names.words.val.length ≤ g.names.words.val.length + count xs ∧
      targets.entries.val.length ≤ t.entries.val.length + count xs ∧
      a.val = List.replicate (rs ++ xs).length false ∧
      c.val = List.replicate (rs ++ xs).length none := by
  induction xs generalizing it g rs t active cache with
  | nil =>
    rw [modules.acquire.Loader.new_loop0,last rest]
    exact ⟨g.names,t,active,cache,by simp,by simpa using s,Words.Embeds.refl _,
      by simp [count],by simp [count],by simpa using flags,by simpa using saved⟩
  | cons r xs ih =>
    rw [List.length_cons] at bound
    have bill : count (r::xs) = 1 + r.aliases.val.length + count xs := by
      simp [count]
      omega
    rw [bill] at space room ⊢
    obtain ⟨j,read,tail,pos⟩ := RustM4.advance (it := it) rest (by simp;omega)
    obtain ⟨key,names,answer,z,b,tab,u,v,intern,get,what,ins,aliases,next,embed,words,entries⟩ :=
      s.next r it.count id (by omega) (by omega)
    obtain ⟨a,pushA,sizeA⟩ := RustM2.push active false (by simp [flags];omega)
    obtain ⟨c,pushC,sizeC⟩ := RustM2.push cache none (by simp [saved];omega)
    have mem : ∀ {α : Type} (x : α), List.replicate rs.length x ++ [x] =
        List.replicate (rs ++ [r]).length x := by
      intro α x
      simp [List.replicate_add]
    obtain ⟨w,table,old,prior,run,ok,more,lim,cap,live,fresh⟩ :=
      ih (it := j) (g := {g with names := u}) (active := a) (cache := c) next tail
        (by simp;omega) (by rw [sizeA,flags,mem]) (by rw [sizeC,saved,mem])
        (by simp;omega) (by change u.words.val.length + _ ≤ _;omega) (by omega)
    simp only [List.append_assoc,List.cons_append,List.nil_append] at ok live fresh
    refine ⟨w,table,old,prior,?_,ok,embed.trans more,?_,by omega,live,fresh⟩
    · rw [modules.acquire.Loader.new_loop0,read]
      subst z
      cases answer <;> simp [intern,get,ins,core.slice.Slice.iter,aliases,pushA,pushC,run]
    · change w.words.val.length ≤ u.words.val.length + count xs at lim
      omega

end RustM4.SourceImage.Resources
