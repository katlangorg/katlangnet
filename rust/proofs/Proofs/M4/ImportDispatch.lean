import Proofs.M4.ImportResponse

/-! A fresh request may be refused without consuming a response.
For all other outcomes it contributes exactly one request, including
a failed fetch or a cancellation. -/

namespace RustM4.SourceImage.Imported

open Aeneas.Std katlang_kernel modules.acquire

abbrev Requests := RustM2.Vec graph.Name

def sent (l : Loader) (v : Requests) := {l with state := {l.state with requests := v}}

def cancelled (l : Loader) := {l with state := {l.state with cancelled := true}}

inductive Answer (l : Loader) (g : graph.Graph) (n : reports.Reports) (r : Request)
    (room : Room) (units : List graph.Unit) (todo : List Step) :
    modules.source.Response → Loader → graph.Graph → reports.Reports →
    List graph.Unit → List Step → Prop where
  | source {text k h out ids tasks} : Reply l g n r room text units todo k h out ids tasks →
      Answer l g n r room units todo (.Source text) k h out ids tasks
  | failed {detail : Text} {code names out} : Words.Inserted g.names names code (.text detail.val) →
      Reported r n out (.Fetch r.target.url code) →
      Answer l g n r room units todo (.Failed detail) (missing l) {g with names} out units todo
  | cancelled : Answer l g n r room units todo .Cancelled (Imported.cancelled l) g n units todo

inductive Fetch (l : Loader) (g : graph.Graph) (n : reports.Reports) (r : Request)
    (item : Resource) (units : List graph.Unit) (todo : List Step) :
    Loader → graph.Graph → reports.Reports → List graph.Unit → List Step → Prop where
  | depth {out} : l.limits.depth.val ≤ r.context.depth.val →
      Reported r n out (.Depth r.target.url l.limits.depth) →
      Fetch l g n r item units todo (missing l) g out units todo
  | count {out} : r.context.depth.val < l.limits.depth.val →
      l.limits.count.val ≤ l.state.requests.val.length →
      Reported r n out (.Count r.target.url l.limits.count) →
      Fetch l g n r item units todo (missing l) g out units todo
  | nested {out} : r.context.depth.val < l.limits.depth.val →
      l.state.requests.val.length < l.limits.count.val → Loading.nested l.profile r none →
      Reported r n out (.Nested r.target.url) →
      Fetch l g n r item units todo (missing l) g out units todo
  | request {room k h out ids tasks} {v : Requests} :
      r.context.depth.val < l.limits.depth.val →
      l.state.requests.val.length < l.limits.count.val → Loading.nested l.profile r (some room) →
      v.val = l.state.requests.val ++ [r.target.url] →
      Answer (sent l v) g n r room units todo item.response k h out ids tasks →
      Fetch l g n r item units todo k h out ids tasks

def FetchRoom (l : Loader) (g : graph.Graph) (r : Request) (item : Resource)
    (todo : List Step) :=
  r.context.depth.val < l.limits.depth.val →
    l.state.requests.val.length < l.limits.count.val →
      ∀ room, Loading.nested l.profile r (some room) →
      match item.response with
      | .Source text => ∀ v : Requests, v.val = l.state.requests.val ++ [r.target.url] →
          Enough (sent l v) g r room text todo
      | .Failed _ => g.names.words.val.length < Usize.max
      | .Cancelled => True

end RustM4.SourceImage.Imported
