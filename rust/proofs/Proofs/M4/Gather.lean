import Proofs.M4.ProviderSet

namespace RustM4.Lookup

open Aeneas.Std katlang_kernel Ownership «structure» solve RustM2

variable {g : graph.Graph} {s : scope.Scopes} {f : Facts}
variable {c : Changes} {t : scope.Index Unit} {vs : Vec Provider}
variable {it : Iter graph.Node} {ns : List graph.Node} {sizes : List Nat}

theorem gather (valid : Addressed g f) (aligned : Aligned s.properties) (known : Indexed g s)
    (ok : Published g f) (tail : Rest it ns) (paths : List.Forall₂ (Depth g) ns sizes)
    (keys : Keys t vs) (closed : Bool)
    (room : c.dependencies.val.length + sizes.sum ≤ Usize.max)
    (space : vs.val.length + ns.length ≤ Usize.max)
    (id : graph.Instance) (index : Aligned f.offers.provided)
    (slots : f.offers.provided.entries.val.length + ns.length ≤ Usize.max) :
    ∃ u d zs last, opens.Facts.providers_loop it f g s id c vs t closed = .ok (u,id,d,zs,last) ∧
      Group g s id f ns vs.val closed u zs.val last ∧ (zs.val.map Provider.key).Nodup ∧
      u.summaries = f.summaries ∧ d.changed = c.changed ∧ Aligned u.offers.provided := by
  induction paths generalizing it t vs closed f c with
  | nil =>
    exact ⟨f,c,vs,closed,by rw [opens.Facts.providers_loop,exhausted tail,bind_ok];rfl,
      .empty,keys.unique,rfl,rfl,index⟩
  | @cons n width ns sizes one _ ih =>
    obtain ⟨k,read,rest⟩ := more tail
    obtain ⟨h,steps,path,rfl⟩ := one
    simp only [List.sum_cons] at room
    simp only [List.length_cons] at space slots
    obtain ⟨out,next,b,run,result,ready,held,eq,flag,used⟩ :=
      target (c := c) valid aligned known ok path (by omega)
    have ok := ok.keep held
    rw [opens.Facts.providers_loop.eq_def,read,bind_ok]
    have budget : b.dependencies.val.length + sizes.sum ≤ Usize.max := by omega
    have validNext : Aligned next.offers.provided := by rwa [result.providers_kept]
    have free : next.offers.provided.entries.val.length + (ns.length + 1) ≤ Usize.max :=
      by rwa [result.providers_kept]
    cases out with
    | Provider i =>
      obtain ⟨new,other,w,add,present,size,bound,fresh,push⟩ := add_key keys n i (by omega)
      cases new with
      | false =>
        have sameList : vs = w := Result.ok_injective push
        subst w
        have old : i ∈ vs.val.map Provider.key := by
          by_contra miss
          cases fresh.mpr miss
        obtain ⟨u,d,zs,last,build,group,unique,same,watch,final⟩ :=
          ih ready ok rest present closed budget (by omega) validNext (by omega)
        rw [size] at group
        exact ⟨u,d,zs,last,by simp [run,add,build],
          .next result (by simp [Posted,old]) group,unique,same.trans eq,watch.trans flag,final⟩
      | true =>
        change alloc.vec.Vec.push vs ⟨n,i⟩ = .ok w at push
        obtain ⟨_,idx,postKey,active,reserve,sent⟩ :=
          post validNext (by omega) id i vs.val (fresh.mp rfl)
        let updated := {next with offers := {next.offers with provided := idx}}
        have addressed : Addressed g updated := ⟨ready.sites,ready.block,ready.member,ready.direct⟩
        have available : Published g updated := ok.keep rfl
        obtain ⟨u,d,zs,last,build,group,unique,same,watch,final⟩ :=
          ih addressed available rest present closed budget (by omega) active
            (by change idx.entries.val.length + ns.length ≤ Usize.max; omega)
        rw [size] at group
        exact ⟨u,d,zs,last,by simp [run,add,push,postKey,updated] at build ⊢; exact build,
          .next result sent group,unique,same.trans eq,watch.trans flag,final⟩
    | Pending =>
      obtain ⟨u,d,zs,last,build,group,unique,same,watch,final⟩ :=
        ih ready ok rest keys false budget (by omega) validNext (by omega)
      exact ⟨u,d,zs,last,by simp [run,build],.next result rfl group,unique,same.trans eq,watch.trans flag,final⟩
    | _ =>
      obtain ⟨u,d,zs,last,build,group,unique,same,watch,final⟩ :=
        ih ready ok rest keys closed budget (by omega) validNext (by omega)
      exact ⟨u,d,zs,last,by simp [run,build],.next result rfl group,unique,same.trans eq,watch.trans flag,final⟩

end RustM4.Lookup
