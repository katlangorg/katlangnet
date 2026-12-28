import Relations.M4.Installed
import Proofs.M4.Patterns
import Proofs.M4.Index

namespace RustM4.Forwarding

open Aeneas.Std katlang_kernel Ownership

variable {t u : scope.Index rewrite.Source} {owner i : graph.Instance} {n : graph.Name}
variable {p : graph.Pattern} {prior : Supply} {b : graph.Capture}

private theorem inserted (aligned : Aligned t) (kind : p.kind = .Bind b)
    (space : t.entries.val.length < Usize.max) (id : graph.Instance) :
    ∃ fresh u, scope.Index.insert t id b.name (⟨id,b.mode⟩ : rewrite.Source) = .ok (fresh,u) ∧
      Aligned u ∧ u.entries.val.length ≤ t.entries.val.length + 1 ∧
      ∀ i n prior, Exact t i n prior → Exact u i n (prior.or (matchesAt id i n p)) := by
  obtain ⟨fresh,k,run,ok,new,more⟩ := insert aligned id b.name ⟨id,b.mode⟩ space
  refine ⟨fresh,k,run,ok,?_⟩
  cases fresh
  · change k = t at more
    subst k
    refine ⟨by omega,?_⟩
    intro i n old read
    cases old
    · have ne : ¬(i = id ∧ n = b.name) := by
        rintro ⟨rfl,rfl⟩
        exact Bool.false_ne_true (new.mpr (by rintro ⟨x,h⟩; cases (read x).mpr h))
      simpa [matchesAt,kind,ne] using read
    exact read
  · obtain ⟨size,lookup⟩ := more
    refine ⟨by simp [size],?_⟩
    intro i n old read v
    rw [lookup,←read]
    by_cases found : i = id ∧ n = b.name
    · obtain ⟨rfl,rfl⟩ := found
      have empty := new.mp rfl
      cases old
      · simp [matchesAt,kind,eq_comm]
      exact False.elim (empty ⟨_,(read _).mp rfl⟩)
    simp [matchesAt,kind,found,←and_assoc]

private theorem append_one (id i : graph.Instance) (n : graph.Name) (old : Supply)
    (p : graph.Pattern) (ps : List graph.Pattern) :
    installed id i n old (p::ps) =
      installed id i n (old.or (matchesAt id i n p)) ps := by
  cases old <;> cases hit : matchesAt id i n p <;> simp [installed,hit]

theorem install_all {g : graph.Graph} {c : walk.PatternWalk} {ps : List graph.Pattern}
    {r : rewrite.Rewrites} (ready : Patterns.Ready g c ps) (table : Aligned r.lifted)
    (room : r.lifted.entries.val.length + ps.length ≤ Usize.max) (id : graph.Instance) :
    ∃ u, rewrite.Rewrites.install_loop g r id c = .ok u ∧ Aligned u.lifted ∧ Extends id ps r u := by
  induction ps generalizing c r with
  | nil =>
    obtain ⟨_,get,_⟩ := Patterns.advance ready
    refine ⟨r,by rw [rewrite.Rewrites.install_loop,get];simp,table,rfl,?_⟩
    intro i n old h
    simpa [installed] using h
  | cons p ps ih =>
    obtain ⟨d,get,next⟩ := Patterns.advance ready
    have tail : Patterns.Ready g d ps := next
    simp only [List.length_cons] at room
    rw [rewrite.Rewrites.install_loop,get]
    simp
    cases kind : p.kind with
    | Bind b =>
      obtain ⟨_,k,run,ok,sz,lookup⟩ := inserted table kind (by omega) id
      obtain ⟨u,walk,valid,same,map⟩ := ih (r := {r with lifted := k}) tail ok
        (by change k.entries.val.length + ps.length ≤ _;omega)
      refine ⟨u,?_,valid,same,?_⟩
      · simpa [run] using walk
      intro i n old h
      rw [append_one]
      exact map i n _ (lookup i n old h)
    | Sequence _ | List _ | Unpack _ | Number _ | Text _ | Boolean _ =>
      obtain ⟨u,walk,valid,same,map⟩ := ih tail table (by omega)
      refine ⟨u,walk,valid,same,?_⟩
      intro i n old h
      simpa [append_one,matchesAt,kind] using map i n old h

end RustM4.Forwarding
