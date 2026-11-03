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
