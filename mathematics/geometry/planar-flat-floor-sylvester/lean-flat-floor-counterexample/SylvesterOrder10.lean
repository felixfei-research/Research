import SylvesterOrderBase
import SylvesterBatch10
namespace Sylvester
set_option maxRecDepth 12000
theorem order10 : certified 92512 113832 batch10 := by
  constructor <;> decide +kernel
theorem len10 : batch10.length = 512 := by decide +kernel
end Sylvester
