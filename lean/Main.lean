import Echr

open Echr.Core.Corpus
open Echr.Core.Defeasible

def main : IO Unit := do
  let chain50 := computeGrounded (makeChainNodes 50) (makeChainEdges 50)
  let cycle20 := computeGrounded (makeChainNodes 20) (makeCycleEdges 20)
  IO.println s!"lean-echr loaded: {coreArticles.length} indexed articles, {explicitTextualCrossRefs.length} explicit textual cross-references, {doctrinalLinkCrossRefs.length} doctrinal links, 9 Level-3 reasoning modules (M1-M9)."
  IO.println s!"dung-50-chain(N48={repr (chain50 "N48")}, N49={repr (chain50 "N49")}), dung-20-cycle(N0={repr (cycle20 "N0")})"
