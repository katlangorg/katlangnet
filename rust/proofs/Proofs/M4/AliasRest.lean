import Relations.M4.HostRules

/-! A chain that comes to rest never returns to a place it has left. The
walk may therefore remember finished chains, and a later chain that
reaches one of them needs no further steps. -/

namespace RustM4.HostRules

open Aeneas.Std katlang_kernel Structural

variable {g : graph.Graph} {keep : graph.Instance → Bool} {p : Path} {t h h' : graph.Node}
  {ns ns' : List graph.Name} {x y : Option Place} {seen : List Place}

theorem Spine.same (a : Spine g t h ns) (b : Spine g t h' ns') : h = h' ∧ ns = ns' := by
  induction a generalizing h' ns' with
  | head get stop =>
    cases b with
    | head _ _ => exact ⟨rfl,rfl⟩
    | dot get' shape _ =>
      rw [get] at get'
      cases get'
      exact (stop _ _ _ _ shape).elim
  | dot get shape _ ih =>
    cases b with
    | head get' stop =>
      rw [get] at get'
      cases get'
      exact (stop _ _ _ _ shape).elim
    | dot get' shape' rest =>
      rw [get] at get'
      cases get'
      rw [shape] at shape'
      cases shape'
      obtain ⟨rfl,rfl⟩ := ih rest
      exact ⟨rfl,rfl⟩

theorem Spine.start (a : Spine g t h ns) : ∃ e, g.nodes.val[t.val]? = some e := by
  cases a with
  | head get _ => exact ⟨_,get⟩
  | dot get _ _ => exact ⟨_,get⟩

theorem Denotes.same (a : Denotes g keep p t x) (b : Denotes g keep p t y) : x = y := by
  cases a with
  | path one get =>
    cases b with
    | path two get' =>
      obtain ⟨rfl,rfl⟩ := one.same two
      rw [get] at get'
      cases get'
      rfl

/-- The chain from a place ends without a cycle. -/
inductive Rests (g : graph.Graph) (keep : graph.Instance → Bool) : Option Place → Prop where
  | left : Rests g keep none
  | ends {x : Place} : target g x.id = none → Rests g keep (some x)
  | hop {x : Place} {t : graph.Node} {next : Option Place} : target g x.id = some t →
      Denotes g keep (inside g keep x.id x.path) t next → Rests g keep next →
      Rests g keep (some x)

/-- The places a chain has left, newest first, and the place it reached. -/
inductive Trail (g : graph.Graph) (keep : graph.Instance → Bool) :
    List Place → Option Place → Prop where
  | nil {x : Option Place} : Trail g keep [] x
  | cons {y : Place} {ys : List Place} {t : graph.Node} {x : Option Place} :
      target g y.id = some t →
      Denotes g keep (inside g keep y.id y.path) t x → Trail g keep ys (some y) →
      Trail g keep (y::ys) x

theorem Trail.after (a : Trail g keep seen x) {y : Place} (mem : y ∈ seen) :
    ∃ t z, target g y.id = some t ∧ Denotes g keep (inside g keep y.id y.path) t z ∧
      (z = x ∨ ∃ w ∈ seen, z = some w) := by
  induction a with
  | nil => cases mem
  | @cons y' ys t x tar next rest ih =>
    rcases List.mem_cons.mp mem with rfl|older
    · exact ⟨t,x,tar,next,.inl rfl⟩
    · obtain ⟨t',z,tar',den,which⟩ := ih older
      refine ⟨t',z,tar',den,.inr ?_⟩
      rcases which with rfl|⟨w,inside,rfl⟩
      · exact ⟨_,List.mem_cons_self,rfl⟩
      · exact ⟨w,List.mem_cons_of_mem _ inside,rfl⟩

theorem Rests.fresh (r : Rests g keep x) :
    ∀ seen, Trail g keep seen x → ∀ y ∈ seen, x ≠ some y := by
  induction r with
  | left =>
    intro _ _ y _ eq
    cases eq
  | ends stop =>
    intro seen trail y mem eq
    cases eq
    obtain ⟨t,_,tar,_⟩ := trail.after mem
    rw [stop] at tar
    cases tar
  | @hop x t next tar den _ ih =>
    intro seen trail y mem eq
    cases eq
    obtain ⟨t',z,tar',den',which⟩ := trail.after mem
    rw [tar] at tar'
    cases tar'
    have same := den.same den'
    subst same
    rcases which with rfl|⟨w,inside,rfl⟩
    · exact ih (x::seen) (.cons tar den trail) x List.mem_cons_self rfl
    · exact ih (x::seen) (.cons tar den trail) w (List.mem_cons_of_mem _ inside) rfl

theorem Rests.chain (r : Rests g keep x) :
    ∀ seen last, Trail g keep seen x → Chain g keep seen last x none := by
  induction r with
  | left => intro _ _ _; exact .left
  | ends stop => intro _ _ _; exact .ends stop
  | hop tar den rest ih =>
    intro seen last trail
    refine .hop tar ?_ den (ih _ _ (.cons tar den trail))
    intro mem
    exact (Rests.hop tar den rest).fresh seen trail _ mem rfl

/-- The target that the newest place of a trail follows. -/
def latest (g : graph.Graph) : List Place → Option graph.Node
  | [] => none
  | y::_ => target g y.id

theorem Trail.latest (a : Trail g keep seen x) {y : Place} (mem : y ∈ seen) :
    ∃ t, HostRules.latest g seen = some t := by
  cases a with
  | nil => cases mem
  | cons tar _ _ => exact ⟨_,tar⟩

/-- A result of the rules is unique. -/
theorem Chain.same {last a b} (l : Chain g keep seen last x a) (r : Chain g keep seen last x b) :
    a = b := by
  induction l generalizing b with
  | left => cases r; rfl
  | ends stop =>
    cases r with
    | ends _ => rfl
    | back tar _ => rw [stop] at tar; cases tar
    | hop tar _ _ _ => rw [stop] at tar; cases tar
  | back tar mem =>
    cases r with
    | ends stop => rw [tar] at stop; cases stop
    | back _ _ => rfl
    | hop _ new _ _ => exact (new mem).elim
  | hop tar new den _ ih =>
    cases r with
    | ends stop => rw [tar] at stop; cases stop
    | back _ mem => exact (new mem).elim
    | hop tar' _ den' rest =>
      rw [tar] at tar'
      cases tar'
      cases den.same den'
      exact ih rest

end RustM4.HostRules
