import TimeTravelZF.CertificateSessionSeedService
import TimeTravelZF.CertificateSessionMinimumLockFinish

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup
open Program PRLogic PRA Parameter
open Pattern (Slots extend)
open Uniform (hypotheses width)
open Uniform.Fields (SeedArgs servicePorts)
open Template.Standard (Admissible)
set_option maxHeartbeats 950000
set_option maxRecDepth 9000
set_option pp.maxSteps 140

variable (b : Setup) (a : SeedArgs) (σ : Slots 2 29) (seed : Term 2 → Term 2)

def seedPorts (xs : Term 2) := servicePorts b.k (searchPorts b.k b.C b.ports xs)

def seedAssumptions := b.z.seedContext b.k (b.seedPorts .zero) b.readerSend b.readerReply a

def jointly := b.protect (extend (extend σ)) (b.seedAssumptions a) seed

def seedSymbols (xs : Term 2) :=
  pairedSymbols b.k b.C b.ports b.z b.readerSend b.readerReply b.orig b.scan b.scannerProof
    (extend (extend σ)) (b.seedAssumptions a) seed xs

variable (F : OpenData 33) (v : Admissible hypotheses σ Uniform.width)

def seedChecked (v : Admissible hypotheses σ Uniform.width) :
    let xs := b.selected F
    b.z.seedScanner b.k (b.seedPorts xs) b.readerSend b.readerReply
      (b.seedSymbols a σ seed xs) a σ :=
  b.seedRow (extend (extend σ)) (b.seedAssumptions a) seed F v.up.up

def entryAt :=
  let xs := b.selected F
  b.z.seedEntry b.k (b.seedPorts xs) b.readerSend b.readerReply (b.seedSymbols a σ seed xs) a σ

def answerAt :=
  let xs := b.selected F
  b.z.seedAnswer b.k (b.seedPorts xs) b.readerSend b.readerReply (b.seedSymbols a σ seed xs) a σ

def minimumAtSeed (v : Admissible hypotheses σ Uniform.width) :=
  let xs := b.selected F
  b.z.seedMinimum b.k (b.seedPorts xs) b.readerSend b.readerReply (b.seedSymbols a σ seed xs)
    a σ v (minimum b.k b.C b.ports b.z)

def departure (v : Admissible hypotheses σ Uniform.width)
    (entry : b.entryAt a σ seed F) (row : b.minimumAtSeed a σ seed F v) :
    let xs := b.selected F
    b.z.seedResult b.k (b.seedPorts xs) b.readerSend b.readerReply (b.seedSymbols a σ seed xs) a σ := by
  let xs := b.selected F
  exact b.z.seedService b.k (searchPorts b.k b.C b.ports xs) b.rest b.back
    (b.seedSymbols a σ seed xs) a σ (selector b.k b.C b.ports b.z) (minimum b.k b.C b.ports b.z)
    v (b.seedChecked a σ seed F v) entry row

def firstCase (v : Admissible hypotheses σ Uniform.width)
    (entry : b.entryAt a σ seed F) (row : b.minimumAtSeed a σ seed F v)
    (answer : b.answerAt a σ seed F) :
    ((b.jointly a σ seed).body F).Launch b.k := by
  let xs := b.selected F
  exact b.z.seedLaunch b.k (b.seedPorts xs) b.readerSend b.readerReply (b.seedSymbols a σ seed xs)
    a σ v (b.departure a σ seed F v entry row) answer

end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup
