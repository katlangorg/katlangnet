import Proofs.M4.ImportDispatch

/-! A fetch failure interns its exact detail. Updating only the
names, request log or cancellation flag preserves all earlier
records and source events. -/

namespace RustM4.SourceImage.Imported

open Aeneas.Std katlang_kernel modules.acquire

variable {rs : List Resource} {cap : Usize} {profile : reader.Profile}
  {base g : graph.Graph} {l : Loader} {units : List graph.Unit} {v : Requests}

theorem Files.renamed {m names} (old : Files rs cap profile base m g units)
    (embed : Words.Embeds g.names names) :
    Files rs cap profile base m {g with names} units := by
  refine ⟨.words old.history embed,old.requests,?_,old.rooted,old.unique⟩
  exact fun _ seen => parsed_later (old.parsed _ seen) embed rfl rfl rfl

theorem Files.sent {url} (old : Files rs cap profile base l.state g units)
    (add : v.val = l.state.requests.val ++ [url]) :
    Files rs cap profile base (Imported.sent l v).state g units := by
  refine old.move rfl ?_ rfl fun _ hit => hit
  change l.state.requests.val.Sublist v.val
  rw [add]
  exact List.sublist_append_left _ _

theorem Files.cancelled (old : Files rs cap profile base l.state g units) :
    Files rs cap profile base (Imported.cancelled l).state g units :=
  old.move rfl (.refl _) rfl fun _ hit => hit

theorem failed {n : reports.Reports} (l : Loader) (r : Request) (detail : Text)
    (index : Words.Indexed g.names) (space : g.names.words.val.length < Usize.max) :
    ∃ code names out, graph.Names.intern g.names (alloc.vec.Vec.deref detail) = .ok (code,names) ∧
      Words.Inserted g.names names code (.text detail.val) ∧
      Loader.refuse l n r.site (.Fetch r.target.url code) = .ok (missing l,out) ∧
      Reported r n out (.Fetch r.target.url code) := by
  obtain ⟨code,names,call,insert⟩ := Words.intern index space (alloc.vec.Vec.deref detail)
  obtain ⟨out,run,report⟩ := refusal l n r.site (.Fetch r.target.url code)
  exact ⟨code,names,out,call,by simpa only [RustM2.deref_val] using insert,run,report⟩

end RustM4.SourceImage.Imported
