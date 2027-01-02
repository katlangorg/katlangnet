import Proofs.M4.SourceRenewingRoom
import Proofs.M4.SourceRenewingBuild
import Proofs.M4.SourceRenewingTables
import Proofs.M4.SourceRenewingWalks
import Proofs.M4.SourceRenewingForward
import Proofs.M4.SourceRenewingCalls
import Proofs.M4.SourceRenewingOccur
import Proofs.M4.SourceRenewingBodies
import Proofs.M4.SourceRenewingAlias
import Proofs.M4.SourceRenewingPrepared
import Proofs.M4.SourceRenewingRewritten

/-! Rewriting on both word sizes. Each occurrence pays for its new
expressions and rows. The storage limit bounds the paid work. The
per-occurrence bound also covers the first occurrence that cannot pay. -/
