import Proofs.M4.OpenCount

namespace RustM4.Lookup

open Aeneas.Std katlang_kernel Ownership «structure» solve

variable {g : graph.Graph} {s : scope.Scopes} {n : graph.Name}
variable {f : Facts} {c : Changes} {i : graph.Instance} {a : Summary}

structure ReadTier (c d : Changes) (width : Nat) : Prop where
  allowance : d.allowance = c.allowance
  lower : c.reads.val ≤ d.reads.val
  upper : d.reads.val + 1 ≤ c.reads.val + width
  deps : d.dependencies.val.length ≤ c.dependencies.val.length + 1
  log : d.answers.val.length ≤ c.answers.val.length + 1

private def pending (c : Changes) (closed : Bool) (v : alloc.vec.Vec graph.Instance) :=
  if closed then c else {c with dependencies := v}

private def finish (f : Facts) (i : graph.Instance) (n : graph.Name) (closed : Bool)
    (found : Resolution) (d : Changes) : Result (Resolution × Changes) :=
  if closed then
    Aeneas.Std.bind (opens.Facts.breadth f i n) fun width =>
      if width > opens.SHORT then
        Aeneas.Std.bind (alloc.vec.Vec.push d.answers (⟨i,n,found⟩ : opens.Answer))
          fun v => .ok (found,{d with answers := v})
      else .ok (found,d)
  else .ok (found,d)

private theorem classify {d : Changes} {o : Option Unit} {v r}
    (empty : scope.Index.get f.offers.answers i n = .ok none)
    (read : f.summaries.val[i.val]? = some a)
    (absence : scope.Index.get f.absent i n = .ok o)
    (push : alloc.vec.Vec.push c.dependencies i = .ok v)
    (count : opens.Facts.count f g s i n (pending c (a.closed || o.isSome) v) = .ok (r,d))
    (ms : List graph.Member)
    (computed : d.reads.val ≤ d.allowance.val → r = tally ms) :
    opens.Facts.offers f g s i n c =
      if d.reads.val ≤ d.allowance.val then
        finish f i n (a.closed || o.isSome) (decideAt i (a.closed || o.isSome) ms) d
      else .ok (.Pending,d) := by
  by_cases paid : d.reads.val ≤ d.allowance.val
  · have eq := computed paid
    subst r
    rcases ms with _|⟨m,_|⟨k,ms⟩⟩ <;> cases h : a.closed <;> cases o <;>
      simp [opens.Facts.offers,empty,summary read,h,absence,Changes.wait,push,
        core.option.Option.is_some,paid,pending,finish,decideAt,tally] at count ⊢ <;>
      rw [count,bind_ok] <;> simp [within,paid]
  cases h : a.closed <;> cases o <;>
    simp [opens.Facts.offers,empty,summary read,h,absence,Changes.wait,push,
      core.option.Option.is_some,paid,pending] at count ⊢ <;>
    rw [count,bind_ok] <;> simp [within,paid]

theorem offers (aligned : Aligned s.properties) (known : Indexed g s) (table : Aligned f.offered)
    (absence : Aligned f.absent) (read : f.summaries.val[i.val]? = some a)
    (index : OpenTables g s f n) (room : c.dependencies.val.length < Usize.max)
    (slots : c.answers.val.length < Usize.max) :
    ∃ r d, opens.Facts.offers f g s i n c = .ok (r,d) ∧ ReadTier c d (scanBound f n) ∧
      (d.reads.val ≤ d.allowance.val → Tier g s f i n r) := by
  obtain ⟨hit,cache,match'⟩ := indexed index.answers i n
  cases hit with
  | some r =>
    refine ⟨r,c,by rw [opens.Facts.offers,cache,bind_ok],⟨rfl,le_rfl,?_,by omega,by omega⟩,
      fun _ => index.recorded i r ((match' r).mp rfl)⟩
    unfold scanBound
    omega
  | none =>
    obtain ⟨o,look,exactly⟩ := indexed absence i n
    let closed := a.closed || o.isSome
    have complete : closed = true ↔ a.closed = true ∨ Entry f.absent i n () := by
      rw [←exactly]
      cases o <;> simp [closed]
    obtain ⟨v,push,eq⟩ := RustM2.push c.dependencies i room
    obtain ⟨stop,ms,r,d,wide,bound,gives,run,bill,answer⟩ :=
      search aligned known table index read (pending c closed v)
    have verdict := classify cache read look push run ms answer
    obtain ⟨allowance,lower,upper,deps,log⟩ := bill
    have used : d.dependencies.val.length ≤ c.dependencies.val.length + 1 := by
      rw [deps]
      cases h : closed <;> simp [pending,eq]
    have count : d.answers = c.answers := by rw [log];cases closed <;> rfl
    have paid : d.allowance = c.allowance := by rw [allowance];cases closed <;> rfl
    have fee : c.reads.val ≤ d.reads.val ∧ d.reads.val + 1 ≤ c.reads.val + scanBound f n := by
      have same : (pending c closed v).reads = c.reads := by cases closed <;> rfl
      rw [same] at lower upper
      exact ⟨lower,by omega⟩
    have cost : ReadTier c d (scanBound f n) :=
      ⟨paid,fee.1,fee.2,used,by rw [count];omega⟩
    split at verdict
    swap
    · exact ⟨_,d,verdict,cost,by intro ok;contradiction⟩
    have here : Tier g s f i n (decideAt i closed ms) := ⟨a,ms,closed,read,gives,complete,rfl⟩
    change opens.Facts.offers f g s i n c = finish f i n closed (decideAt i closed ms) d at verdict
    rw [verdict]
    cases gate : closed with
    | false => exact ⟨_,d,rfl,cost,fun _ => by rwa [gate] at here⟩
    | true =>
      rw [gate] at here
      simp only [finish,↓reduceIte,wide,bind_ok]
      split
      · obtain ⟨xs,added,size⟩ := RustM2.push d.answers (⟨i,n,decideAt i true ms⟩ : opens.Answer)
          (by rwa [count])
        exact ⟨decideAt i true ms,{d with answers := xs},by rw [added,bind_ok],
          ⟨paid,fee.1,fee.2,used,by simp [size,count]⟩,fun _ => here⟩
      exact ⟨_,d,rfl,cost,fun _ => here⟩

end RustM4.Lookup
