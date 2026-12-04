---
name: brand-guidelines
description: Applies Anthropic's official brand colors and typography to any sort of artifact that may benefit from having Anthropic's look-and-feel. Use it when brand colors or style guidelines, visual formatting, or company design standards apply.
license: Complete terms in LICENSE.txt
---

# Anthropic Brand Styling

## Overview

To access Anthropic's official brand identity and style resources, use this skill.

**Keywords**: branding, corporate identity, visual identity, post-processing, styling, brand colors, typography, Anthropic brand, visual formatting, visual design

## Brand Guidelines

### Colors

**Main Colors:**

- Dark: `#141413` - Primary text and dark backgrounds
- Light: `#faf9f5` - Light backgrounds and text on dark
- Mid Gray: `#b0aea5` - Secondary elements
- Light Gray: `#e8e6dc` - Subtle backgrounds

**Accent Colors:**

- Orange: `#d97757` - Primary accent
- Blue: `#6a9bcc` - Secondary accent
- Green: `#788c5d` - Tertiary accent

### Typography

- **Headings**: Use Poppins. If it is unavailable, use Arial.
- **Body text**: Use Lora. If it is unavailable, use Georgia.
- For the closest match, install Poppins and Lora in the environment where the artifact will be rendered.

## Features

### Font Guidance

- Use Poppins for headings 24pt and larger, and Lora for body text.
- If either font is unavailable, use its fallback: Arial for headings and Georgia for body text.
- Check the rendered artifact to ensure the typography remains readable.

### Text Styling

- Use Poppins for headings 24pt and larger and Lora for body text, with the fallbacks above when needed.
- Choose text colors with sufficient contrast against their backgrounds.
- Preserve the document's existing text hierarchy and formatting where possible.

### Shape and Accent Colors

- Use orange, blue, and green for non-text shapes and accents where appropriate.
- Choose accents to support the content and maintain a consistent visual hierarchy.

## Technical Details

### Font Management

- This skill provides styling guidance; it does not install fonts or apply formatting automatically.
- Use system-installed Poppins and Lora fonts when available. Otherwise, use Arial for headings and Georgia for body text.
- For the closest match to the brand typography, install Poppins and Lora in the environment where the artifact will be rendered.

### Color Application

- When editing a PowerPoint file with `python-pptx`, use its `RGBColor` class to set the brand colors listed above.
- Check the rendered artifact because color appearance may vary across systems.
