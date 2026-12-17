-- Root module: everything here builds with no `sorry` and only the standard axioms
-- (propext, Classical.choice, Quot.sound).

-- A374605 / A374606: carry counts for the Whipple-transformed sums
import NTLab.Bala374605
import NTLab.Bala374606

-- A357559: Apéry-number background
import NTLab.Apery
import NTLab.AperyOdd
import NTLab.Bala357559Rec
import NTLab.Bala357559Lucas
import NTLab.ValGlue

-- A357559: contiguity relations (Gosper certificates)
import NTLab.Bala357559Contig
import NTLab.Bala357559Contig3
import NTLab.Bala357559Contig4
import NTLab.Bala357559Contig5
import NTLab.Bala357559Contig6
import NTLab.Bala357559Contig7
import NTLab.Bala357559Contig8

-- A357559: arithmetic glue, m = 2 .. 8
import NTLab.Bala357559Glue
import NTLab.Bala357559Glue3
import NTLab.Bala357559Glue4
import NTLab.Bala357559Val5
import NTLab.Bala357559Val6
import NTLab.Bala357559Val7
import NTLab.Bala357559Val8

-- A357559: hypothesis-free statements of Bala's conjectures (the proved cases)
import NTLab.Bala357559

-- A357512: odd moments of the Apéry numbers for ζ(3), sharp form with exact exceptional primes
import NTLab.Apery3
import NTLab.Bala357512Contig5
import NTLab.Apery3WRec
import NTLab.Bala357512Core
import NTLab.PowSumDvd
import NTLab.Bala357512Sharp

-- A357512: the prime case (Theorem T1) and the prime 3
import NTLab.PInt
import NTLab.Apery3Expand
import NTLab.T1Expand
import NTLab.FaulhaberModP
import NTLab.Bala357512T1
import NTLab.Bala357512T1Three
