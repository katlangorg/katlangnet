import Proofs.M4.NativeCore

/-! Combine both visible namespaces with the caller-supplied operations.
Interning the four intrinsic names last keeps these declarations intact. -/

namespace RustM4.SourceImage.Allocation

open Aeneas.Std katlang_kernel RustM2.Encoding

variable {g h t : graph.Graph} {i owner root : graph.Instance}
  {m d : graph.Member} {ids : List Choice} {ops : Slice prelude.Operation}

def Installed (g : graph.Graph) (owner root : graph.Instance) (d : graph.Member)
    (ops : Slice prelude.Operation) : Prop :=
  ∀ {u : graph.Graph} {a b c e}, Preserved g u →
    Words.Spells u.names a (.text (units "string")) →
    Words.Spells u.names b (.text (units "Algorithm")) →
    Words.Spells u.names c (.text (units "Invoke")) →
    Words.Spells u.names e (.text (units "Arguments")) →
    Catalogue u ⟨owner,root,d,a,b,c,e⟩ ops

theorem WithMath.finish {pairs extra} (core : WithMath g owner root d m ids i)
    (library : Pairs g h owner root functions pairs)
    (host : Series h t owner (ops.val.map externalOp) extra) :
    Installed t owner root d ops := by
  intro u a b c e frame str alg invoke args
  have book := core.roster.append library.distinct library.delta.length
  have all := book.append host.distinct host.delta.length
  obtain ⟨outside,tail⟩ := List.nodup_cons.mp core.roster.unique
  obtain ⟨neq,unseen⟩ := not_or.mp (mt List.mem_cons.mpr outside)
  have miss := (List.nodup_cons.mp tail).1
  have keep {x z} (fact : Offers g owner x z) (mem : z.2 ∈ i::ids.map Prod.snd) :
      Offers u owner x z := by
    have ne : z.2 ≠ owner := by intro eq;rw [eq] at mem;exact unseen mem
    have alt : z.2 ≠ root := by intro eq;rw [eq] at mem;exact miss mem
    exact (host.delta.still (library.delta.still fact ne alt) ne).later frame
  refine ⟨str,alg,invoke,args,ids,i,m,pairs,extra,
    transfer core.names (fun _ _ mem x =>
      keep x (List.mem_cons_of_mem _ (List.mem_map_of_mem mem))),
    keep core.directive (List.mem_cons_self ..),
    (host.delta.keeps (library.delta.keeps core.declaration)).later frame,
    transfer library.present ?_,transfer host.present (fun _ _ _ x => x.later frame),
    (host.delta.own _ (library.delta.own _ core.top)).later frame,
    (host.delta.other _ _ _ _ (Ne.symm neq) (library.delta.math _ core.group)).later frame,
    all.unique⟩
  intro fn pair mem facts
  have ne : pair.2.2 ≠ owner := by
    have prior := core.roster.inside owner (List.mem_cons_self ..)
    have lower := (library.distinct.inside pair.2.2 (List.mem_map_of_mem mem)).1
    intro eq
    rw [eq] at lower
    omega
  exact ⟨(host.delta.still facts.1 ne).later frame,(host.delta.keeps facts.2).later frame⟩

end RustM4.SourceImage.Allocation
